/-
  Rv64mcFaithful.ProofF.Walk.Cut

  **The cut predicates of `verifier::walk`** (`Rv64mc.GenF.Verifier.Walk`, 1,345 instructions;
  `campaign/faithful/maps/walk.md`, section 5), in order from the entry, for the parts wave E1 proves. Label `N` is
  instruction `N`, at `0x800077e4 + 4N`. Throughout, `R0` and `m0` are the entry's registers and memory, `live0` its
  live set and `τ0` its top; `sp = R0 .x2 - 0x620` (`spOf`) is the function's stack pointer, the transcript lives at
  `sp + 0xf8` (`tA`). Each cut is a structure whose fields are the conjuncts the Python twin
  (`campaign/faithful/contract-fuzz/contracts/walk_cuts.py`, `CUTS`) checks one by one, under the same names.

  **What every cut carries.**
  * The frame (`Fr`): the entry's precondition, `sp`, the write set since the entry (`FrameW` of `WalkC`'s
    `HeapW`), the static data and the code as at entry, the callee-saved area (`Saved`), and the bytecode, which the
    write set misses.
  * The Model's run so far (`model`): the result of each step passed, as run equalities from `walkT0` in program
    order, each the `some` a callee's post or a check on the path gives (so a part reads it off its own calls).
  * The transcript (`transcript`): `TranscriptAtH` at `tA` of the Model's state, the proof's blocks `pbs`.
  * The live values the rest reads, in registers and frame slots (section 2 of the map), with each buffer's
    capacity, pointer and length words, and the blocks they own.
  * The heap (`HeapAt`): the live set the entry's and the blocks the cut names, up to order, the allocator in memory,
    and (`budget`, which only `BoolVerdict` needs) `τ + walkOwnP ≤ τ0 + spentTo j + own`: the top within the drifts
    of the first `j` entries of `walkCosts` (`walk`'s own buffers counted in full from the start) less the own
    buffers not yet allocated (`own` is what the cut's own buffers so far charge). `budget_call` and `budget_own`
    turn it into the room each later call and each own allocation needs.
  * The callees' `¬ Fail` facts passed so far (`noFail`), each at the Model state its call was made in, so that the
    stop stays exact: a run that stops after the cut stops at a `walkFail` disjunct further on or without room.

  **The cuts** (labels): `C1` (151, after `next_scalars(8)`, both results), `C2` (215, after `build_layout`, both
  results), `C3` (301, after `verify_bus_balance` and the constraints' count), `C4` (432, after `grind_check`, both
  results), `C5` (586, after `table_sumcheck`, both results), `C6` (639, the tables' loop head), `C7` (662, the
  values' loop head), `CT` (709, the tables done), `C8` (756, the public claims' loop head), `C8x` (840, the public
  claims done), `C9` (908, after `ring_switch`, both results), `C10` (998, after `verify_stacked_opening`, both
  results), `COk` (1197, the summary written), and the `Err` ladder's joins `E522`, `E511`, `E501`, `E498`, `E488`,
  `E477`, `E479`, `E437`, `E1053`, `E1068`, `E1079`: the `Err` niche in the slot, the Model's `none` without a
  `walkFail` disjunct (`ErrFin`), the blocks not yet freed. The slot's second and third words are not stated:
  `WalkPost`'s `none` arm reads the niche alone.

  ## Main definitions

  * `spOf`, `tA`, `sl`, `Saved`, `Fr`, `HeapAt`, `spentTo`, `V`, `Bk`, the runs `RunA` to `RunR`, the cuts

  ## Main results

  * `budget_call`, `budget_own`: the room a call or an own allocation needs, from a cut's budget
-/

import Rv64mcFaithful.ProofF.Walk.Defs

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ExtendClaimsFail capTo)
open Rv64mc.ProofF.Bus.VerifyBusBalance (VerifyBusBalanceFail BusResultAtH)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckFail RowsAtH)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail vsoRun)

/-! ## The budget -/

/-- **The drifts of the first `j` entries of `walkCosts`**: `walk`'s own buffers (entry 0), then the calls. -/
def spentTo (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (j : Nat) : Nat :=
  (((walkCosts bc pi pf).take j).map (·.2)).sum

/-- A call's peak fits the run's after the drifts before it. -/
theorem take_add_get_le : ∀ (cs : List (Nat × Nat)) (j : Nat) (h : j < cs.length),
    ((cs.take j).map (·.2)).sum + (cs[j]'h).1 ≤ seqP cs
  | (p, d) :: rest, 0, _ => by simp [seqP]
  | (p, d) :: rest, j + 1, h => by
    have ih := take_add_get_le rest j (by simpa using h)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ, seqP] at ih ⊢
    omega

/-- **The room a call needs**: at a cut whose budget has passed `j` entries of `walkCosts`, the `j`-th entry's peak
fits `walkP` above the entry's top. -/
theorem budget_call {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {τ τ0 own j : Nat}
    (hb : τ + walkOwnP bc pi pf ≤ τ0 + spentTo bc pi pf j + own) (ho : own ≤ walkOwnP bc pi pf)
    (hj : j < (walkCosts bc pi pf).length) :
    τ + ((walkCosts bc pi pf)[j]'hj).1 ≤ τ0 + walkP bc pi pf := by
  have := take_add_get_le (walkCosts bc pi pf) j hj
  unfold spentTo at hb; unfold walkP; omega

/-- **The room an own allocation needs**: an allocation of `a` bytes that the own buffers still charge (`own + a`
within `walkOwnP`), at a cut past entry 0, fits `walkP` above the entry's top. -/
theorem budget_own {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {τ τ0 own a j : Nat}
    (hb : τ + walkOwnP bc pi pf ≤ τ0 + spentTo bc pi pf j + own) (ho : own + a ≤ walkOwnP bc pi pf) :
    τ + a ≤ τ0 + walkP bc pi pf := by
  have := seqP_take_drop (walkCosts bc pi pf) j
  unfold spentTo at hb; unfold walkP; omega

/-! ## The frame -/

/-- `walk`'s stack pointer: the entry's less the frame (`0x620` bytes, label 0). -/
abbrev spOf (R0 : Reg → Word) : Word := R0 .x2 - 0x620#64

/-- The frame slot at `sp + o`. -/
abbrev sl (R0 : Reg → Word) (o : Nat) : Word := spOf R0 + BitVec.ofNat 64 o

/-- The transcript's address, `sp + 0xf8` (written by the inlined `Transcript::new`, labels 110 to 145). -/
abbrev tA (R0 : Reg → Word) : Word := sl R0 0xf8

/-- The allocator's static, `ALLOC` (`s9`, and `sp + 0xe8` from label 537). -/
abbrev allocW (env : EnvH) : Word := BitVec.ofNat 64 env.alloc.heap

/-- The `Err` niche of `Result<Summary, VerifierError>`'s first word. -/
abbrev errTag : Word := BitVec.ofNat 64 GenF.Layouts.ResultSummary.Err.tag

/-- **The callee-saved area** (labels 1 to 13, restored by 522 to 534): `ra` and `s0 .. s11` of the entry. -/
def Saved (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sl R0 0x618) = R0 .x1 ∧ M.getMem (sl R0 0x610) = R0 .x8 ∧ M.getMem (sl R0 0x608) = R0 .x9 ∧
    M.getMem (sl R0 0x600) = R0 .x18 ∧ M.getMem (sl R0 0x5f8) = R0 .x19 ∧ M.getMem (sl R0 0x5f0) = R0 .x20 ∧
    M.getMem (sl R0 0x5e8) = R0 .x21 ∧ M.getMem (sl R0 0x5e0) = R0 .x22 ∧ M.getMem (sl R0 0x5d8) = R0 .x23 ∧
    M.getMem (sl R0 0x5d0) = R0 .x24 ∧ M.getMem (sl R0 0x5c8) = R0 .x25 ∧ M.getMem (sl R0 0x5c0) = R0 .x26 ∧
    M.getMem (sl R0 0x5b8) = R0 .x27

/-! ## The Model's values -/

/-- `log_memory`: the low limb of the first announced scalar (`announcedRust`). -/
def lmOf (ann : List E) : BitVec 64 := (Model.limbs (ann.getD 0 0)).1

/-- The six table rows: the low limbs of the announced scalars `1 ..= 6`. -/
def rowsOf (ann : List E) : List (BitVec 64) := ((ann.drop 1).take 6).map fun v => (Model.limbs v).1

/-- `log_inv_rate`: the low limb of the last announced scalar. -/
def rateOf (ann : List E) : BitVec 64 := (Model.limbs (ann.getD 7 0)).1

/-- **The announced scalars' checks** (labels 156 to 207): eight of them (`NextScalarsLengthObligation`), every high
limb zero, the rate in `1 ..= 4`. -/
def AnnChecks (ann : List E) : Prop :=
  ann.length = 8 ∧ (ann.all fun v => (Model.limbs v).2 = 0#64) = true ∧ 1#64 ≤ rateOf ann ∧ rateOf ann ≤ 4#64

/-- Word `k` of the public input (`digestWordsRust`). -/
def pw (pi : List (BitVec 8)) (k : Nat) : Word := (Model.digestWordsRust pi).getD k 0

/-- The grind's bits (labels 346 to 428): `grinding_bits(n_constraints + 3)`. -/
def bitsOf (l : Model.LayoutRust) : Nat := Model.grindingBitsRust (BitVec.ofNat 128 (nConstraintsOf l + 3) - 1#128)

/-- `xi`'s powers (`powers(xi, n_constraints + 3)`). -/
def xiPowers (l : Model.LayoutRust) (xi : E) : List E :=
  (Model.powersM (Model.limbs xi) (nConstraintsOf l + 3)).map Model.ofLimbsW

/-- The public input's claim `k` (`k < 2`): column `k`, the public point, the half's evaluation at the challenge. -/
def pubClaim (pi : List (BitVec 8)) (pc : E) (pt : List E) (k : Nat) : Option ColumnClaim :=
  let h := Model.digestHalvesRust pi
  let ab := if k = 0 then (h.1.1, h.2.1) else (h.1.2, h.2.2)
  (Model.multilinearEvalRust [Model.eNew ab.1, Model.eNew ab.2] [pc]).map fun v => ⟨k, pt, v⟩

/-- The public point: `MEMORY_0`'s `variable_count` zeros, the challenge first. -/
def pubPoint (v : Nat) (pc : E) : List E := (List.replicate v (0 : E)).set 0 pc

/-- The Keccak output's claims (`QKECCAK = 4`): none or one. -/
def kClaims (ko : Model.KeccakOpenings) : List ColumnClaim :=
  ko.outputs.toList.map fun pw => (⟨4, pw.1, pw.2⟩ : ColumnClaim)

/-! ### What the own buffers charge so far (`HeapAt.budget`'s `oc`) -/

/-- The claims' capacity and length after the tables' loop (`tableClaimsCap`), from the bus claims. -/
def capT (bus : Model.BusResultRust) (evs : List (List E × List E)) : Nat :=
  tableClaimsCap evs 4 bus.claims.length

/-- The claims' length after the tables' loop. -/
def lenT (bus : Model.BusResultRust) (evs : List (List E × List E)) : Nat :=
  bus.claims.length + (evs.map fun e => e.2.length).sum

/-- `table_rows`' buffer, then the tables' loop through `t` tables and, inside table `t`, its reserve and `j`
clones. -/
def ocTables (bus : Model.BusResultRust) (evs : List (List E × List E)) (t j : Nat) : Nat :=
  alignSize 48 + tableClaimsB (evs.take t) 4 bus.claims.length +
    (if j = 0 then 0 else
      reserveB GenF.Layouts.ColumnClaim.byteSize (capT bus (evs.take t)) (lenT bus (evs.take t))
          ((evs.getD t ([], [])).2.length) +
        j * allocP (GenF.Layouts.E.byteSize * (evs.getD t ([], [])).1.length))

/-- After the tables' loop: the public point and `k` clones, `p` pushes onto the claims. -/
def ocPub (bus : Model.BusResultRust) (evs : List (List E × List E)) (v k p : Nat) : Nat :=
  ocTables bus evs evs.length 0 + allocP (GenF.Layouts.E.byteSize * v) + k * allocP (GenF.Layouts.E.byteSize * v) +
    pushesB GenF.Layouts.ColumnClaim.byteSize p (capT bus evs) (lenT bus evs)

/-! ## The frame, the heap, the transcript -/

/-- **A buffer of capacity `c` at `ptr` holding the claims `cs` first**, owning `bs` (its block, then the claims'
points'): `ColumnClaimsAtH` without the header, inside the tables' loop where the length word is stale. -/
def ClaimBuf (M : MachineState) (ptr : Word) (c : Nat) (cs : List ColumnClaim) (bs : List Hole) : Prop :=
  ∃ (buf : List Hole) (ebs : List (List Hole)), cs.length ≤ c ∧ c < 2 ^ 64 ∧
    ptr.toNat + GenF.Layouts.ColumnClaim.byteSize * c < 2 ^ 64 ∧
    BufH ptr (GenF.Layouts.ColumnClaim.byteSize * c) buf ∧
    ebs.length = cs.length ∧
    (∀ k (h : k < cs.length) (h' : k < ebs.length),
      ColumnClaimAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.ColumnClaim.byteSize * k)) cs[k] ebs[k]) ∧
    bs = buf ++ ebs.flatten

variable (env : EnvH) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (bbs pbs live0 : List Hole)
  (R0 : Reg → Word) (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **What every cut keeps**: the entry's precondition (on `R0`, `m0`), the stack pointer, the write set since the
entry (`WalkC`'s), the static data and the code as at entry, the callee-saved area, the bytecode (its header in
the caller's stack and its blocks among the entry's, both outside the write set). -/
structure Fr : Prop where
  pre : WalkPre env bc pi pf bbs pbs live0 [] τ0 R0 m0
  sp : regs .x2 = spOf R0
  frame : FrameW (HeapW env live0 [] WalkOut R0 m0) m0 m
  static : env.Static m
  code : m.code = m0.code
  saved : Saved R0 m
  bytecode : BytecodeAtH m (R0 .x11) bc bbs

/-- **The heap at a cut**: the live set the entry's and `own` (the blocks `walk` holds, named by the cut), fresh,
in the heap and distinct, the allocator in memory, and the budget (`budget`, which the stop's exactness needs): the
top within the drifts of the first `j` entries of `walkCosts`, less the own buffers not yet allocated (`oc` is what
those allocated charge, within `walkOwnP`). -/
structure HeapAt (own : List Hole) (j oc : Nat) : Prop where
  perm : live.Perm (own ++ live0)
  fresh : ∀ b ∈ own, b ∉ live0 ∧ InHeapB env b
  nodup : own.Nodup
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧ τ + walkOwnP bc pi pf ≤ τ0 + spentTo bc pi pf j + oc
  charged : oc ≤ walkOwnP bc pi pf

/-- **The transcript at `t`** in the frame, reading the entry's proof (`a3`), owning the proof's blocks. -/
structure Tr (t : Model.TState) : Prop where
  at_ : TranscriptAtH env m (tA R0) t pbs
  proof : proofAddr m (tA R0) = R0 .x13

/-- **The public input's words** at `sp + 0xc8` .. `0xe0` (labels 167 to 170), in the order the public claims' zip
reads them (labels 739 to 746): word 3, 2, 1, 0. -/
def PubWords : Prop :=
  m.getMem (sl R0 0xc8) = pw pi 3 ∧ m.getMem (sl R0 0xd0) = pw pi 2 ∧ m.getMem (sl R0 0xd8) = pw pi 1 ∧
    m.getMem (sl R0 0xe0) = pw pi 0

/-- **The announced scalars' buffer** at `ptr` with capacity word `cap` (`8`, `NextScalarsC`'s `collectCap 8`),
owning `bA`; only freed (labels 511, 1255). -/
def AnnBuf (ptr cap : Word) (bA : List Hole) : Prop := cap = 8#64 ∧ BufH ptr (16 * 8) bA

/-- **`table_rows`' buffer** at `ptr` (48 bytes, allocated at 180), holding the rows, owning `bR`. -/
def RowsBuf (ptr : Word) (rows : List (BitVec 64)) (bR : List Hole) : Prop :=
  rows.length = 6 ∧ BufH ptr 48 bR ∧ ∀ k (h : k < rows.length), m.getMem (ptr + BitVec.ofNat 64 (8 * k)) = rows[k]

/-- **The halves' buffer** (`next_scalars(2)`) at `ptr`, capacity word `cap` (`collectCap 2 = 4`), owning `bH`;
only freed. -/
def HalvesBuf (ptr cap : Word) (bH : List Hole) : Prop := cap = 4#64 ∧ BufH ptr (16 * 4) bH

/-- **The OOD sample** in the frame (labels 266 to 272, 282): the point's capacity at `sp + 0xa0` (`read_ood`'s
`vars`, its length), its pointer at `0x98`, its length at `0x70`, the value's limbs at `0x80`, `0x78`, owning `bO`. -/
def OodAt (ood : List E × E) (bO : List Hole) : Prop :=
  m.getMem (sl R0 0xa0) = BitVec.ofNat 64 ood.1.length ∧ m.getMem (sl R0 0x70) = BitVec.ofNat 64 ood.1.length ∧
    ood.1.length < 2 ^ 32 ∧ EListAtH m (m.getMem (sl R0 0x98)) (ood.1.map Model.limbs) ∧
    BufH (m.getMem (sl R0 0x98)) (16 * ood.1.length) bO ∧
    m.getMem (sl R0 0x80) = (Model.limbs ood.2).1 ∧ m.getMem (sl R0 0x78) = (Model.limbs ood.2).2

/-- **The layout** at `sp + 0x4f0` (the `memcpy` at 224 and the stores 228 to 230), borrowing the bytecode. -/
def LayAt (l : Model.LayoutRust) (bL : List Hole) : Prop := LayoutAtH m (sl R0 0x4f0) l (R0 .x11) bL

/-! ## The Model's run, step by step -/

/-- **The Model's values a cut names**, in program order (a cut fixes those of the steps it has passed; the rest are
free): the announced scalars, the layout, the root, the OOD sample, the bus result, `xi` and the target, the
evaluations, the public challenge and `MEMORY_0`'s placement, the public claims, the Keccak openings and the stream's
positions around `verify_keccak`, the ring switch's result, `QKECCAK`'s placement, and the transcript after each
step (`t1` after step 1, `t2` the commit, `t3` `read_ood`, `t4` `verify_bus_balance`, `tg` the grind, `tx` `xi`,
`t5` `table_sumcheck`, `t6` the public input, `t7` `verify_keccak`, `t8` `ring_switch`). -/
structure V where
  ann : List E
  l : Model.LayoutRust
  root : List (BitVec 8)
  ood : List E × E
  bus : Model.BusResultRust
  xi : E
  target : E
  evs : List (List E × List E)
  pc : E
  m0p : Model.PlacementRust
  ko : Model.KeccakOpenings
  kS : Nat
  kE : Nat
  pcs : List ColumnClaim
  rs : E × Model.RingWeightRust
  q : Model.PlacementRust
  t1 : Model.TState
  t2 : Model.TState
  t3 : Model.TState
  t4 : Model.TState
  tg : Model.TState
  tx : Model.TState
  t5 : Model.TState
  t6 : Model.TState
  t7 : Model.TState
  t8 : Model.TState

/-- The rate, as a number. -/
abbrev V.rate (v : V) : Nat := (rateOf v.ann).toNat

/-- **The column claims before the ring switch** (`claimsOf`). -/
abbrev V.claims (v : V) : List ColumnClaim := claimsOf v.bus v.evs v.pcs v.ko

/-- **The stack claims `verify_stacked_opening` reads** (`stackClaimsOf`). -/
abbrev V.scs (v : V) : List (Model.StackWeightRust × E) :=
  stackClaimsOf v.l v.q v.rs.2 v.rs.1 v.claims v.ood.1 v.ood.2

/-- **Step 1 passed** (labels 150 to 231): `next_scalars(8)`'s `some`, the checks, `build_layout`'s `some`, the
stack's log checked; `stA` follows. -/
structure RunA (v : V) : Prop where
  ns : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = some (v.ann, v.t1)
  checks : AnnChecks v.ann
  built : Model.buildLayoutRust bc.len (lmOf v.ann) (rowsOf v.ann) = some v.l
  stk : 16 ≤ v.l.stackLog ∧ v.l.stackLog ≤ 30
  ns8F : ¬ nextScalarsFail 8 (walkT0 bc pi pf)

/-- **Steps 2 and 3 passed** (labels 232 to 299): the commit, `read_ood`, `verify_bus_balance`, each `some`, with
their callees' `¬ Fail`. -/
structure RunB (v : V) : Prop where
  a : RunA bc pi pf v
  commit : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1 (Model.stackShape v.l.stackLog v.rate).2).run
    v.t1 = some (v.root, v.t2)
  ood : (Model.readOodRust v.l.stackLog 15).run v.t2 = some (v.ood, v.t3)
  vbb : (Model.verifyBusBalanceRust v.l bc).run v.t3 = some (v.bus, v.t4)
  ns2F : ¬ nextScalarsFail 2 v.t1
  oodF : ¬ readOodFail v.l.stackLog v.t2
  vbbF : ¬ VerifyBusBalanceFail v.l bc v.t3

/-- **Step 4's grind, `xi` and the target passed** (labels 300 to 584). -/
structure RunG (v : V) : Prop where
  b : RunB bc pi pf v
  grind : (Model.TM.grindCheck (bitsOf v.l)).run v.t4 = some ((), v.tg)
  sample : Model.TM.sample.run v.tg = some (v.xi, v.tx)
  dot : Model.dotRust ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.bus.totals = some v.target
  grindF : ¬ grindFail (bitsOf v.l) v.t4

/-- **Step 4 passed** (`table_sumcheck`'s `some`, six evaluations: one per table of a layout `build_layout` made). -/
structure RunC (v : V) : Prop where
  g : RunG bc pi pf v
  ts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
    ((xiPowers v.l v.xi).take (nConstraintsOf v.l))
    ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.bus.point v.target).run v.tx = some (v.evs, v.t5)
  tsF : ¬ TableSumcheckFail v.l.tables v.l.tableLogHeights v.bus.forms ((xiPowers v.l v.xi).drop (nConstraintsOf v.l))
    v.target v.tx
  evsLen : v.evs.length = 6

/-- **Step 5's challenge and `MEMORY_0`'s placement passed** (labels 709 to 727): the sample, `committed(0)`'s
`some`, a nonzero variable count (the bounds check at 727). -/
structure RunP (v : V) : Prop where
  c : RunC bc pi pf v
  pub : (Model.publicInputRust v.l pi).run v.t5 = some (v.pcs, v.t6)
  sample : ∃ t, Model.TM.sample.run v.t5 = some (v.pc, t)
  m0 : v.l.committed 0 = some v.m0p
  vars : 0 < v.m0p.variableCount
  pcsEq : v.pcs = [0, 1].filterMap (pubClaim pi v.pc (pubPoint v.m0p.variableCount v.pc))

/-- **Step 6 passed** (labels 840 to 901): the Keccak row's checks and `verify_keccak`'s `some`. -/
structure RunK (v : V) : Prop where
  p : RunP bc pi pf v
  keccak : (Model.keccakPhaseRust v.l v.evs).run v.t6 = some ((v.ko, v.kS, v.kE), v.t7)
  kF : ¬ keccakFail v.l v.evs v.t6

/-- **Step 7 and `QKECCAK`'s placement passed** (labels 902 to 931). -/
structure RunR (v : V) : Prop where
  k : RunK bc pi pf v
  ring : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 = some (v.rs, v.t8)
  ringF : ¬ grindFail 13 v.t7
  q : v.l.committed 4 = some v.q

/-- **What every `Err` exit keeps**: the slot's first word the `Err` niche, the Model's `none` and no `walkFail`
disjunct (each failing step's `none` without its callee's `Fail`, the steps before it with theirs), the frame. -/
structure ErrFin : Prop where
  fr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  tag : m.getMem (R0 .x10) = errTag
  model : Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf

/-! ## The blocks `walk` holds -/

/-- **The blocks a cut names**: the announced scalars', `table_rows`', the layout's, the halves', the OOD point's,
the bus result's (its claims' first), `xi`'s powers', the evaluations', the claims' (at `0x328`), the public
point's, `verify_keccak`'s slices' (`inputs.2`), the stack claims'. -/
structure Bk where
  bA : List Hole
  bR : List Hole
  bL : List Hole
  bH : List Hole
  bO : List Hole
  bB : List Hole
  bX : List Hole
  bE : List Hole
  bC : List Hole
  bP : List Hole
  bK : List Hole
  bS : List Hole

/-- The blocks held through `verify_bus_balance`. -/
abbrev Bk.toB (k : Bk) : List Hole := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ k.bB

/-- The bus result's fields but its claims (moved to `0x328` at 605 to 607), from `0x298`. -/
def BusRest (bus : Model.BusResultRust) (bB : List Hole) : Prop :=
  ∃ b2 b3 b4 b5, EVecAtH m (sl R0 0x298) (bus.bytecodePoint.map Model.limbs) b2 ∧
    EVecAtH m (sl R0 0x2b0) (bus.point.map Model.limbs) b3 ∧ FormVecsAtH m (sl R0 0x2c8) bus.forms b4 ∧
    EVecAtH m (sl R0 0x2e0) (bus.totals.map Model.limbs) b5 ∧ bB = b2 ++ b3 ++ b4 ++ b5

/-! ## The cuts from the entry to `table_sumcheck` -/

/-- **`C1`, label 151**: after `next_scalars(8)`, by cases on the Model. `s2` the bytecode, `s7` the slot, the
public input's words in `s3`, `s4`, `s6`, `s8`. -/
structure C1 : Prop where
  fr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  bcReg : regs .x18 = R0 .x11
  slot : regs .x23 = R0 .x10
  words : regs .x24 = pw pi 3 ∧ regs .x22 = pw pi 2 ∧ regs .x20 = pw pi 1 ∧ regs .x19 = pw pi 0
  noFail : ¬ nextScalarsFail 8 (walkT0 bc pi pf)
  result : match (Model.TM.nextScalars 8).run (walkT0 bc pi pf) with
    | some (ann, t1) => ∃ bA, EVecAtH m (sl R0 0x418) (ann.map Model.limbs) bA ∧
        m.getMem (sl R0 0x418) = 8#64 ∧ Tr env pbs R0 m t1 ∧ HeapAt env bc pi pf live0 τ0 live m bA 2 0
    | none => m.getMem (sl R0 0x418) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
        HeapAt env bc pi pf live0 τ0 live m [] 2 0

/-- **`C2`, label 215**: after `build_layout`, by cases on the Model; the announced scalars checked. `s3` the rate,
`s4`, `s9` the allocator, `s7` the slot, `s8` `table_rows`' buffer, `s10`, `s11` the announced buffer's pointer and
capacity. -/
structure C2 (v : V) (k : Bk) : Prop where
  fr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  model : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = some (v.ann, v.t1) ∧ AnnChecks v.ann
  noFail : ¬ nextScalarsFail 8 (walkT0 bc pi pf)
  slot : regs .x23 = R0 .x10
  rate : regs .x19 = rateOf v.ann
  alloc : regs .x25 = allocW env ∧ regs .x20 = allocW env + 8#64
  ann : AnnBuf (regs .x26) (regs .x27) k.bA
  rows : RowsBuf m (regs .x24) (rowsOf v.ann) k.bR
  words : PubWords pi R0 m
  transcript : Tr env pbs R0 m v.t1
  result : match Model.buildLayoutRust bc.len (lmOf v.ann) (rowsOf v.ann) with
    | some l => m.getMem (sl R0 0x418) ≠ errTag ∧ LayoutAtH m (sl R0 0x418) l (R0 .x11) k.bL ∧
        HeapAt env bc pi pf live0 τ0 live m (k.bA ++ k.bR ++ k.bL) 3 (alignSize 48)
    | none => m.getMem (sl R0 0x418) = errTag ∧ HeapAt env bc pi pf live0 τ0 live m (k.bA ++ k.bR) 3 (alignSize 48)

/-- **What `C3` to `C5` share** (labels 301 to 586): the slot in `s7`, the announced buffer in `s10`, `s11`,
`table_rows`' pointer at `0x88`, the rate at `0x90`, the halves' capacity at `0xa8`, `ALLOC + 8` at `0xf0`, the root,
the OOD sample, the bus result (its claims' capacity `4`), the layout, the public input's words. -/
structure Hd (v : V) (k : Bk) : Prop where
  fr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  slot : regs .x23 = R0 .x10
  alloc8 : m.getMem (sl R0 0xf0) = allocW env + 8#64
  ann : AnnBuf (regs .x26) (regs .x27) k.bA
  rows : RowsBuf m (m.getMem (sl R0 0x88)) (rowsOf v.ann) k.bR
  rate : m.getMem (sl R0 0x90) = BitVec.ofNat 64 v.rate
  halvesCap : m.getMem (sl R0 0xa8) = 4#64
  root : DigestAtH m (sl R0 0x260) v.root
  ood : OodAt R0 m v.ood k.bO
  bus : BusResultAtH m (sl R0 0x280) v.bus k.bB ∧ m.getMem (sl R0 0x280) = 4#64
  layout : LayAt R0 m v.l k.bL
  words : PubWords pi R0 m

/-- **`C3`, label 301**: after `commit`, `read_ood`, `verify_bus_balance` and the constraints' count (in `a0`); `s5`
the halves' pointer, `s9` the allocator. -/
structure C3 (v : V) (k : Bk) : Prop where
  hd : Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  model : RunB bc pi pf v
  nC : regs .x10 = BitVec.ofNat 64 (nConstraintsOf v.l)
  alloc : regs .x25 = allocW env
  halves : HalvesBuf (regs .x21) 4#64 k.bH
  transcript : Tr env pbs R0 m v.t4
  heap : HeapAt env bc pi pf live0 τ0 live m k.toB 6 (alignSize 48)

/-- **`C4`, label 432**: after `grind_check` (its result in `a0`), by cases on the Model; `s6` the constraints'
count, `s8` it plus 3, `s0`, `s5` the halves' capacity and pointer. -/
structure C4 (v : V) (k : Bk) : Prop where
  hd : Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  model : RunB bc pi pf v
  grindF : ¬ grindFail (bitsOf v.l) v.t4
  nC : regs .x22 = BitVec.ofNat 64 (nConstraintsOf v.l) ∧ regs .x24 = BitVec.ofNat 64 (nConstraintsOf v.l + 3)
  alloc : regs .x25 = allocW env
  halves : HalvesBuf (regs .x21) (regs .x8) k.bH
  heap : HeapAt env bc pi pf live0 τ0 live m k.toB 6 (alignSize 48)
  result : match (Model.TM.grindCheck (bitsOf v.l)).run v.t4 with
    | some ((), tg) => regs .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ Tr env pbs R0 m tg
    | none => regs .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag

/-- **`C5`, label 586**: after `table_sumcheck`, by cases on the Model; `xi`'s powers at `sp + 0x2f8` (pointer also
at `0x68` and in `s3`), the bus point's pointer at `0x60`, the totals' in `s2`; `ALLOC` at `0xe8`; `s0`, `s5` the
halves. -/
structure C5 (v : V) (k : Bk) : Prop where
  hd : Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  model : RunG bc pi pf v
  tsF : ¬ TableSumcheckFail v.l.tables v.l.tableLogHeights v.bus.forms ((xiPowers v.l v.xi).drop (nConstraintsOf v.l))
    v.target v.tx
  alloc : m.getMem (sl R0 0xe8) = allocW env
  halves : HalvesBuf (regs .x21) (regs .x8) k.bH
  totP : regs .x18 = m.getMem (sl R0 0x2e8) ∧ m.getMem (sl R0 0x60) = m.getMem (sl R0 0x2b8)
  xi : EVecAtH m (sl R0 0x2f8) ((xiPowers v.l v.xi).map Model.limbs) k.bX ∧ regs .x19 = m.getMem (sl R0 0x300) ∧
    m.getMem (sl R0 0x68) = m.getMem (sl R0 0x300)
  result : match (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.bus.point
      v.target).run v.tx with
    | some (evs, t5) => RowsAtH m (sl R0 0x418) evs k.bE ∧
        m.getMem (sl R0 0x418) = BitVec.ofNat 64 v.l.tables.length ∧
        Tr env pbs R0 m t5 ∧ HeapAt env bc pi pf live0 τ0 live m (k.toB ++ k.bX ++ k.bE) 8 (alignSize 48)
    | none => m.getMem (sl R0 0x418) = BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.tag ∧
        HeapAt env bc pi pf live0 τ0 live m (k.toB ++ k.bX) 8 (alignSize 48)

/-! ## From the claims' loops to the opening -/

/-- **What every cut from the tables' loop to the opening shares** (labels 639 to 998): the frame, the slot at
`0xb0`, the words saved at 537 and 591 to 594 (`ALLOC`, `ALLOC + 8`, `table_rows`', the halves', the announced
buffer's, the totals' pointer at `0x40`, the bus point's at `0x60`, `xi`'s at `0x68`), the rate, the
buffers held since `C5`, the evaluations at `0x310` (their pointer at `0x30`, count at `0x38`, end at `0xb8`), the
layout, the public input's words. -/
structure Md (v : V) (k : Bk) : Prop where
  fr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  slot : m.getMem (sl R0 0xb0) = R0 .x10
  alloc : m.getMem (sl R0 0xe8) = allocW env ∧ m.getMem (sl R0 0xf0) = allocW env + 8#64
  ptrs : m.getMem (sl R0 0x40) = m.getMem (sl R0 0x2e8) ∧ m.getMem (sl R0 0x60) = m.getMem (sl R0 0x2b8) ∧
    m.getMem (sl R0 0x68) = m.getMem (sl R0 0x300)
  ann : AnnBuf (m.getMem (sl R0 0x50)) (m.getMem (sl R0 0x48)) k.bA
  rows : RowsBuf m (m.getMem (sl R0 0x88)) (rowsOf v.ann) k.bR
  rate : m.getMem (sl R0 0x90) = BitVec.ofNat 64 v.rate
  halves : HalvesBuf (m.getMem (sl R0 0x58)) (m.getMem (sl R0 0xa8)) k.bH
  busRest : BusRest R0 m v.bus k.bB
  xi : EVecAtH m (sl R0 0x2f8) ((xiPowers v.l v.xi).map Model.limbs) k.bX
  evs : RowsAtH m (sl R0 0x310) v.evs k.bE ∧ m.getMem (sl R0 0x30) = m.getMem (sl R0 0x318) ∧
    m.getMem (sl R0 0x38) = BitVec.ofNat 64 v.evs.length ∧
    m.getMem (sl R0 0xb8) = m.getMem (sl R0 0x318) + BitVec.ofNat 64 (48 * v.evs.length)
  layout : LayAt R0 m v.l k.bL
  words : PubWords pi R0 m

/-- The blocks held from the tables' loop on, but the claims', the public point's and later ones; the OOD point's
until it moves into the stack claims (label 972). -/
abbrev Bk.toM (k : Bk) : List Hole := k.toB ++ k.bX ++ k.bE

/-- `GLOBAL_COLUMN_BASES` at `sp + 0x438` (labels 615 to 625), the tables' zip's first iterator. -/
def Bases : Prop := ∀ j < 6, m.getMem (sl R0 (0x438 + 8 * j)) = BitVec.ofNat 64 (Model.globalColumnBasesRust.getD j 0)

/-- **`C6`, label 639**: the tables' loop head at table `t < 6`: the claims at `0x328` the bus's and the first `t`
tables' (`tableClaimsRust`), at their capacity so far; `a6 = t`, `s5` table `t`'s row; the OOD sample. -/
structure C6 (v : V) (k : Bk) (t : Nat) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  root : DigestAtH m (sl R0 0x260) v.root
  model : RunC bc pi pf v
  idx : t < 6 ∧ regs .x16 = BitVec.ofNat 64 t ∧ regs .x21 = m.getMem (sl R0 0x318) + BitVec.ofNat 64 (48 * t)
  slotReg : regs .x23 = R0 .x10
  bases : Bases R0 m
  ood : OodAt R0 m v.ood k.bO
  claims : ColumnClaimsAtH m (sl R0 0x328) (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t)) k.bC ∧
    m.getMem (sl R0 0x328) = BitVec.ofNat 64 (capT v.bus (v.evs.take t))
  transcript : Tr env pbs R0 m v.t5
  heap : HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC) 8 (ocTables v.bus v.evs t 0)

/-- The claims of table `t`'s first `j` values (`tableClaimsRust`'s inner map). -/
def rowClaims (v : V) (t j : Nat) : List ColumnClaim :=
  ((((v.evs.getD t ([], [])).2.zipIdx).take j).map fun (value, column) =>
    (⟨Model.globalColumnBasesRust.getD t 0 + column, (v.evs.getD t ([], [])).1, value⟩ : ColumnClaim))

/-- The claims' capacity inside table `t`, after its reserve (`do_reserve`'s rule, label 705). -/
def capIn (v : V) (t : Nat) : Nat :=
  let c := capT v.bus (v.evs.take t)
  let n := lenT v.bus (v.evs.take t)
  let a := (v.evs.getD t ([], [])).2.length
  if n + a ≤ c then c else max (max (2 * c) (n + a)) 4

/-- **`C7`, label 662**: table `t`'s value `j` (`j < |values|`): its point cloned (owning `bN`, `s6` its pointer,
`8` when the point is empty; `s11` its length), not yet stored; the claims' buffer (pointer at `0x330`, the length
word stale) the bus's, the first `t` tables' and table `t`'s first `j` claims, at `capIn`; `s1` value `j`'s
second limb, `s4`, `s7` value `j`'s limbs, `s2` its column, `s3` the claim's slot plus 24, `s8` its index, `s9` the
values left, `s5` the row; `t` at `0xc0`. -/
structure C7 (v : V) (k : Bk) (t j : Nat) (bN : List Hole) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  root : DigestAtH m (sl R0 0x260) v.root
  model : RunC bc pi pf v
  idx : t < 6 ∧ m.getMem (sl R0 0xc0) = BitVec.ofNat 64 t ∧
    regs .x21 = m.getMem (sl R0 0x318) + BitVec.ofNat 64 (48 * t) ∧ j < (v.evs.getD t ([], [])).2.length
  bases : Bases R0 m
  ood : OodAt R0 m v.ood k.bO
  claims : ClaimBuf m (m.getMem (sl R0 0x330)) (capIn v t)
      (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t) ++ rowClaims v t j) k.bC ∧
    m.getMem (sl R0 0x328) = BitVec.ofNat 64 (capIn v t)
  rg : regs .x24 = BitVec.ofNat 64 (lenT v.bus (v.evs.take t) + j) ∧
    regs .x19 = m.getMem (sl R0 0x330) + BitVec.ofNat 64 (48 * (lenT v.bus (v.evs.take t) + j) + 24) ∧
    regs .x18 = BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0 + j) ∧
    regs .x25 = BitVec.ofNat 64 ((v.evs.getD t ([], [])).2.length - j) ∧
    regs .x9 = m.getMem (regs .x21 + 0x20#64) + BitVec.ofNat 64 (16 * j + 8) ∧
    (regs .x20, regs .x23) = Model.limbs ((v.evs.getD t ([], [])).2.getD j 0)
  clone : regs .x27 = BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length ∧
    EListAtH m (regs .x22) ((v.evs.getD t ([], [])).1.map Model.limbs) ∧
    BufH (regs .x22) (16 * (v.evs.getD t ([], [])).1.length) bN ∧
    ((v.evs.getD t ([], [])).1 = [] → regs .x22 = 8#64)
  transcript : Tr env pbs R0 m v.t5
  heap : HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC ++ bN) 8 (ocTables v.bus v.evs t (j + 1))

/-- **`CT`, label 709**: the tables' loop done: the claims the bus's and every table's, at `capT`. -/
structure CT (v : V) (k : Bk) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  root : DigestAtH m (sl R0 0x260) v.root
  model : RunC bc pi pf v
  ood : OodAt R0 m v.ood k.bO
  claims : ColumnClaimsAtH m (sl R0 0x328) (v.bus.claims ++ Model.tableClaimsRust v.evs) k.bC ∧
    m.getMem (sl R0 0x328) = BitVec.ofNat 64 (capT v.bus v.evs)
  slotReg : regs .x23 = R0 .x10
  transcript : Tr env pbs R0 m v.t5
  heap : HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC) 8 (ocTables v.bus v.evs v.evs.length 0)

/-- The public point's `Vec` at `sp + 0x340` (`from_elem`, label 724; its first element the challenge, 731, 732),
capacity `variable_count`, its pointer also at `0xc0` (754). -/
def PubPt (v : V) (bP : List Hole) : Prop :=
  EVecAtH m (sl R0 0x340) ((pubPoint v.m0p.variableCount v.pc).map Model.limbs) bP ∧
    m.getMem (sl R0 0x340) = BitVec.ofNat 64 v.m0p.variableCount ∧ m.getMem (sl R0 0xc0) = m.getMem (sl R0 0x348)

/-- **`C8`, label 756**: the public claims' loop with `k < 2` claims pushed, `next` having returned `(k, pair k)` at
`sp + 0x358`; the zip at `0x418` past `k + 1` items (its pairs the public input's words 0 and 2, 1 and 3); the
claims the tables' and the first `k` public claims, at `capTo`; `s4` the public point's pointer, `s10` its length,
`s8`, `s11` the challenge's limbs, `s5` the halves' pointer. -/
structure C8 (v : V) (k : Bk) (n : Nat) (bQ : List Hole) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  root : DigestAtH m (sl R0 0x260) v.root
  model : RunP bc pi pf v
  idx : n < 2
  slotReg : regs .x23 = R0 .x10
  ood : OodAt R0 m v.ood k.bO
  point : PubPt R0 m v k.bP ∧ regs .x20 = m.getMem (sl R0 0x348) ∧
    regs .x26 = BitVec.ofNat 64 v.m0p.variableCount ∧ (regs .x24, regs .x27) = Model.limbs v.pc ∧
    regs .x21 = m.getMem (sl R0 0x58)
  zip : m.getMem (sl R0 0x418) = BitVec.ofNat 64 (n + 1) ∧ m.getMem (sl R0 0x420) = 2#64 ∧
    m.getMem (sl R0 0x428) = 0#64 ∧ m.getMem (sl R0 0x430) = 1#64 ∧
    m.getMem (sl R0 0x438) = BitVec.ofNat 64 (n + 1) ∧ m.getMem (sl R0 0x440) = 2#64 ∧
    m.getMem (sl R0 0x448) = pw pi 0 ∧ m.getMem (sl R0 0x450) = pw pi 2 ∧
    m.getMem (sl R0 0x458) = pw pi 1 ∧ m.getMem (sl R0 0x460) = pw pi 3
  item : m.getMem (sl R0 0x358) = 1#64 ∧ m.getMem (sl R0 0x360) = BitVec.ofNat 64 n ∧
    m.getMem (sl R0 0x368) = pw pi n ∧ m.getMem (sl R0 0x370) = pw pi (n + 2)
  claims : ColumnClaimsAtH m (sl R0 0x328) (v.bus.claims ++ Model.tableClaimsRust v.evs ++ v.pcs.take n) bQ ∧
    m.getMem (sl R0 0x328) = BitVec.ofNat 64 (capTo (capT v.bus v.evs) (lenT v.bus v.evs + n))
  transcript : Tr env pbs R0 m v.t6
  heap : HeapAt env bc pi pf live0 τ0 live m (k.toM ++ bQ ++ k.bP) 8 (ocPub v.bus v.evs v.m0p.variableCount n n)

/-- **`C8x`, label 840**: the public claims pushed (step 5 done); the claims at `capTo`; the public point. -/
structure C8x (v : V) (k : Bk) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  root : DigestAtH m (sl R0 0x260) v.root
  model : RunP bc pi pf v
  ood : OodAt R0 m v.ood k.bO
  point : PubPt R0 m v k.bP
  claims : ColumnClaimsAtH m (sl R0 0x328) (v.bus.claims ++ Model.tableClaimsRust v.evs ++ v.pcs) k.bC ∧
    m.getMem (sl R0 0x328) = BitVec.ofNat 64 (capTo (capT v.bus v.evs) (lenT v.bus v.evs + 2))
  halvesReg : regs .x21 = m.getMem (sl R0 0x58)
  transcript : Tr env pbs R0 m v.t6
  heap : HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC ++ k.bP) 8 (ocPub v.bus v.evs v.m0p.variableCount 2 2)

/-- **`C9`, label 908**: after `ring_switch`, by cases on the Model; step 6 done: the claims with the Keccak
output's (`claims` of `V`), `verify_keccak`'s slices' buffer (`inputs.2`: capacity `s3`, pointer `s6`), the stream's
positions in `s7`, `s8`; `s9`, `s10`, `s11` reloaded (846 to 848). -/
structure C9 (v : V) (k : Bk) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  root : DigestAtH m (sl R0 0x260) v.root
  model : RunK bc pi pf v
  ringF : ¬ grindFail 13 v.t7
  ood : OodAt R0 m v.ood k.bO
  point : PubPt R0 m v k.bP
  claims : ColumnClaimsAtH m (sl R0 0x328) v.claims k.bC ∧
    m.getMem (sl R0 0x328) = BitVec.ofNat 64 (capTo (capT v.bus v.evs) (lenT v.bus v.evs + 2 + (kClaims v.ko).length))
  slices : ∃ c, regs .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧
    EListAtH m (regs .x22) (v.ko.inputs.2.map Model.limbs) ∧ BufH (regs .x22) (16 * c) k.bK
  pos : regs .x23 = BitVec.ofNat 64 v.kS ∧ regs .x24 = BitVec.ofNat 64 v.kE
  rg : regs .x25 = allocW env ∧ regs .x26 = m.getMem (sl R0 0x50) ∧ regs .x27 = m.getMem (sl R0 0x48)
  result : match (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 with
    | some ((rt, w), t8) =>
        m.getMem (sl R0 (0x418 + GenF.Layouts.ResultERingWeight.tagOffset)) ≠
          BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.tag ∧
        EAtH m (sl R0 0x418) (Model.limbs rt) ∧
        (∃ bW, RingWeightOwnsH m (sl R0 0x428) w bW ∧ Tr env pbs R0 m t8 ∧
          HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC ++ k.bP ++ k.bK ++ bW) 10
            (ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (kClaims v.ko).length)))
    | none => m.getMem (sl R0 (0x418 + GenF.Layouts.ResultERingWeight.tagOffset)) =
          BitVec.ofNat 64 GenF.Layouts.ResultERingWeight.Err.tag ∧
        HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC ++ k.bP ++ k.bK) 10
          (ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (kClaims v.ko).length))

/-- The stack claims' count before the OOD claim's push: the ring claim and the claims on the stack. -/
def nStack (v : V) : Nat := 1 + (v.claims.filterMap (Model.onStackRust v.l)).length

/-- What the own buffers charge at the opening: the public phase's, the ring claim's box, the OOD claim's push. -/
def ocOpen (v : V) : Nat :=
  ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (kClaims v.ko).length) + alignSize GenF.Layouts.StackClaim.byteSize +
    pushesB GenF.Layouts.StackClaim.byteSize 1 (capTo 1 (nStack v)) (nStack v)

/-- **`C10`, label 998**: after `verify_stacked_opening` (its result in `a0`, `a1`), by cases on the Model; the
ring switch passed, `QKECCAK`'s placement, the stack claims at `0x358` (`stackClaimsOf`, capacity after the OOD
claim's push; the ring weight and the OOD point moved into them), `extend_desugared`'s `¬ Fail`; `s1 = -1`,
`s3`, `s6` the slices' buffer, `s7`, `s8` the stream's positions. The root's copy at `0x260` is not kept: the
callee owns and overwrites it (`VsoOut`). -/
structure C10 (v : V) (k : Bk) : Prop where
  md : Md env bc pi pf bbs pbs live0 R0 m0 τ0 regs m v k
  model : RunR bc pi pf v
  extF : ¬ ExtendClaimsFail v.claims v.l
  point : PubPt R0 m v k.bP
  claims : ColumnClaimsAtH m (sl R0 0x328) v.claims k.bC
  slices : ∃ c, regs .x19 = BitVec.ofNat 64 c ∧ v.ko.inputs.2.length ≤ c ∧ c < 2 ^ 60 ∧
    BufH (regs .x22) (16 * c) k.bK
  stk : StackClaimsAtH m (sl R0 0x358) v.scs k.bS ∧
    m.getMem (sl R0 0x358) = BitVec.ofNat 64 (capTo (capTo 1 (nStack v)) (nStack v + 1))
  pos : regs .x23 = BitVec.ofNat 64 v.kS ∧ regs .x24 = BitVec.ofNat 64 v.kE ∧ regs .x9 = 0xffffffffffffffff#64
  heap : HeapAt env bc pi pf live0 τ0 live m
    (k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bB ++ k.bX ++ k.bE ++ k.bC ++ k.bP ++ k.bK ++ k.bS) 12 (ocOpen v)
  result : match vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) with
    | some ((), t9) => regs .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ Tr env pbs R0 m t9
    | none => regs .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
        ¬ vsoFail v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate)

/-- **`COk`, label 1197**: the `Summary` written (`verifyExecutionRust`'s `some`, owning `table_rows`' buffer and the
bus's `bytecode_point`), the stack claims, the slices' buffer, the public point, the claims and the evaluations
freed; `xi`'s powers, the totals, the forms, the bus point, the halves, the layout and the announced buffer left. -/
structure COk (k : Bk) (bS bT bF bQ : List Hole) : Prop where
  fr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  model : ∃ s, Model.verifyExecutionRust bc pi pf = some s ∧ ¬ walkFail bc pi pf ∧ SummaryAtH m (R0 .x10) s bS
  alloc : m.getMem (sl R0 0xe8) = allocW env ∧ m.getMem (sl R0 0xf0) = allocW env + 8#64
  xi : ∃ xs, EVecAtH m (sl R0 0x2f8) xs k.bX ∧ m.getMem (sl R0 0x68) = m.getMem (sl R0 0x300)
  totals : ∃ xs, EVecAtH m (sl R0 0x2e0) xs bT ∧ m.getMem (sl R0 0x40) = m.getMem (sl R0 0x2e8)
  forms : ∃ fs, FormVecsAtH m (sl R0 0x2c8) fs bF
  busPt : ∃ xs, EVecAtH m (sl R0 0x2b0) xs bQ ∧ m.getMem (sl R0 0x60) = m.getMem (sl R0 0x2b8)
  halves : HalvesBuf (m.getMem (sl R0 0x58)) (m.getMem (sl R0 0xa8)) k.bH
  layout : ∃ l, LayAt R0 m l k.bL
  ann : AnnBuf (m.getMem (sl R0 0x50)) (m.getMem (sl R0 0x48)) k.bA
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (bS ++ k.bX ++ bT ++ bF ++ bQ ++ k.bH ++ k.bL ++ k.bA) j oc

/-! ## The `Err` ladder's joins

Each join frees what is left and falls to the next; `ErrFin` holds at every one. The budget's index and charge are
the parts' choice (`∃ j oc`): the ladder only frees. -/

/-- **`E522`, the epilogue** (from 308, 317 and 510; 1254 and 1264 reach 522 on the `Ok` path): nothing left. -/
structure E522 : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m [] j oc

/-- **`E511`** (from 316, and from 510 when `s11 ≠ 0`): the announced buffer in `s10`, `s11`. -/
structure E511 (bA : List Hole) : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  ann : AnnBuf (regs .x26) (regs .x27) bA
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m bA j oc

/-- **`E501`** (from 322, 326 and 500): `table_rows`' buffer in `s8`, the allocator in `s4`, `s9`. -/
structure E501 (bA bR : List Hole) : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  ann : AnnBuf (regs .x26) (regs .x27) bA
  rows : BufH (regs .x24) 48 bR
  alloc : regs .x25 = allocW env ∧ regs .x20 = allocW env + 8#64
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (bA ++ bR) j oc

/-- **`E498`** (from 327, 332 and 497): the layout at `sp + 0x4f0` to drop, `table_rows`' buffer in `s8`, the
announced buffer in `s10`, `s11`, the allocator in `s4`, `s9`. -/
structure E498 (bA bR bL : List Hole) : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  ann : AnnBuf (regs .x26) (regs .x27) bA
  rows : BufH (regs .x24) 48 bR
  layout : ∃ l, LayAt R0 m l bL
  alloc : regs .x25 = allocW env ∧ regs .x20 = allocW env + 8#64
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (bA ++ bR ++ bL) j oc

/-- **`E488`** (from 336, 487 and 1137): as `E498`, with the halves' buffer (capacity `s0`, pointer `s5`). -/
structure E488 (bA bR bL bH : List Hole) : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  ann : AnnBuf (regs .x26) (regs .x27) bA
  rows : BufH (regs .x24) 48 bR
  layout : ∃ l, LayAt R0 m l bL
  halves : HalvesBuf (regs .x21) (regs .x8) bH
  alloc : regs .x25 = allocW env ∧ regs .x20 = allocW env + 8#64
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (bA ++ bR ++ bL ++ bH) j oc

/-- **What `E477`, `E479` and `E437` share**: `E488`'s registers and blocks but `table_rows`' (in `s8` at `E477`, at
`sp + 0x88` at `E437`, which loads `s8`), the OOD point (capacity at `0xa0`, pointer at `0x98`), without the heap. -/
structure Eo (bA bL bH bO : List Hole) : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  ann : AnnBuf (regs .x26) (regs .x27) bA
  layout : ∃ l, LayAt R0 m l bL
  halves : HalvesBuf (regs .x21) (regs .x8) bH
  alloc : regs .x25 = allocW env ∧ regs .x20 = allocW env + 8#64
  ood : ∃ c, m.getMem (sl R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (m.getMem (sl R0 0x98)) (16 * c) bO

/-- **`E477`** (from 340 and 476): `Eo`, the blocks held. -/
structure E477 (bA bR bL bH bO : List Hole) : Prop where
  e : Eo env bc pi pf bbs pbs live0 R0 m0 τ0 regs m bA bL bH bO
  rows : BufH (regs .x24) 48 bR
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (bA ++ bR ++ bL ++ bH ++ bO) j oc

/-- **`E479`** (from 1136): `E477` past its capacity test, `a3` the OOD point's capacity, nonzero. -/
structure E479 (bA bR bL bH bO : List Hole) : Prop where
  e : E477 env bc pi pf bbs pbs live0 R0 m0 τ0 live regs m bA bR bL bH bO
  cap : regs .x13 = m.getMem (sl R0 0xa0) ∧ regs .x13 ≠ 0#64

/-- **`E437`** (from 433, 829 and 839): `Eo`, with the bus result at `sp + 0x280` whole. -/
structure E437 (bA bR bL bH bO bB : List Hole) : Prop where
  e : Eo env bc pi pf bbs pbs live0 R0 m0 τ0 regs m bA bL bH bO
  rows : BufH (m.getMem (sl R0 0x88)) 48 bR
  bus : ∃ bus, BusResultAtH m (sl R0 0x280) bus bB
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (bA ++ bR ++ bL ++ bH ++ bO ++ bB) j oc

/-- **What the ladder from `E1079` on holds**: the cuts' common frame words and buffers, the Model's values only
up to existence. -/
structure Late (k : Bk) : Prop where
  fin : ErrFin env bc pi pf bbs pbs live0 R0 m0 τ0 regs m
  alloc : m.getMem (sl R0 0xe8) = allocW env ∧ m.getMem (sl R0 0xf0) = allocW env + 8#64
  ptrs : m.getMem (sl R0 0x40) = m.getMem (sl R0 0x2e8) ∧ m.getMem (sl R0 0x60) = m.getMem (sl R0 0x2b8) ∧
    m.getMem (sl R0 0x68) = m.getMem (sl R0 0x300)
  ann : AnnBuf (m.getMem (sl R0 0x50)) (m.getMem (sl R0 0x48)) k.bA
  rows : BufH (m.getMem (sl R0 0x88)) 48 k.bR
  halves : HalvesBuf (m.getMem (sl R0 0x58)) (m.getMem (sl R0 0xa8)) k.bH
  layout : ∃ l, LayAt R0 m l k.bL
  busRest : ∃ bus, BusRest R0 m bus k.bB
  xi : ∃ xs, EVecAtH m (sl R0 0x2f8) xs k.bX
  evs : ∃ evs, RowsAtH m (sl R0 0x310) evs k.bE
  claims : ∃ cs, ColumnClaimsAtH m (sl R0 0x328) cs k.bC

/-- **The registers the late ladder's frees read** (held from 726 and 846 to 850, reloaded by none of the paths into
`E1068` and `E1079`): the allocator (`s4`, `s9`), the halves' pointer (`s5`), `table_rows`' (`s8`), the announced
buffer (`s10`, `s11`), the forms' address (`s0 = sp + 0x2c8`, label 1118). -/
def LateRegs : Prop :=
  regs .x20 = allocW env + 8#64 ∧ regs .x25 = allocW env ∧ regs .x21 = m.getMem (sl R0 0x58) ∧
    regs .x24 = m.getMem (sl R0 0x88) ∧ regs .x26 = m.getMem (sl R0 0x50) ∧ regs .x27 = m.getMem (sl R0 0x48) ∧
    regs .x8 = sl R0 0x2c8

/-- **`E1079`** (from 1069, 1078 and 822): `Late`, and the OOD point when `s2 = 1` (not yet
moved into the stack claims). -/
structure E1079 (k : Bk) : Prop where
  late : Late env bc pi pf bbs pbs live0 R0 m0 τ0 regs m k
  rg : LateRegs env R0 regs m
  ood : (regs .x18 = 1#64 ∧ ∃ c, m.getMem (sl R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (m.getMem (sl R0 0x98)) (16 * c) k.bO) ∨ (regs .x18 = 0#64 ∧ k.bO = [])
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC) j oc

/-- **`E1068`** (from 1009, 1032, 1058, 1067 and 1291): `E1079`'s, with the public point (capacity at `0x340`,
pointer at `0xc0`). -/
structure E1068 (k : Bk) : Prop where
  late : Late env bc pi pf bbs pbs live0 R0 m0 τ0 regs m k
  rg : LateRegs env R0 regs m
  ood : (regs .x18 = 1#64 ∧ ∃ c, m.getMem (sl R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (m.getMem (sl R0 0x98)) (16 * c) k.bO) ∨ (regs .x18 = 0#64 ∧ k.bO = [])
  point : ∃ c, m.getMem (sl R0 0x340) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (m.getMem (sl R0 0xc0)) (16 * c) k.bP
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC ++ k.bP) j oc

/-- **`E1053`** (from 1049, `ring_switch`'s `Err`, and 1033, `committed(4)`'s `None` after the ring weight's
drop; 1290 enters at 1059, inside the block): `E1068`'s, with `verify_keccak`'s slices' buffer (capacity `s3`,
pointer `s6`), the OOD point live. -/
structure E1053 (k : Bk) : Prop where
  late : Late env bc pi pf bbs pbs live0 R0 m0 τ0 regs m k
  ood : ∃ c, m.getMem (sl R0 0xa0) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (m.getMem (sl R0 0x98)) (16 * c) k.bO
  point : ∃ c, m.getMem (sl R0 0x340) = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧
    BufH (m.getMem (sl R0 0xc0)) (16 * c) k.bP
  slices : ∃ c, regs .x19 = BitVec.ofNat 64 c ∧ c < 2 ^ 60 ∧ BufH (regs .x22) (16 * c) k.bK
  alloc : regs .x25 = allocW env
  annRegs : regs .x26 = m.getMem (sl R0 0x50) ∧ regs .x27 = m.getMem (sl R0 0x48)
  heap : ∃ j oc, HeapAt env bc pi pf live0 τ0 live m (k.toM ++ k.bC ++ k.bP ++ k.bK) j oc

end Rv64mc.ProofF.Walk.Cut

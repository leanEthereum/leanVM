/-
  Rv64mcFaithful.ProofF.Walk.Stages

  **`walk`'s Model run, stage by stage, and the two functions of it that `WalkC` states**: where the run stops
  (`walkFail`) and how much heap it needs (`walkP`). Both follow `Model.walkBodyRust` step by step, from the
  transcript `verify_execution` starts (`walkT0`), over exactly the Model stages the post and the cuts use, so that
  each callee's `Fail` and peak sits at the Model arguments `walk` passes at that call (two read registers: `vkFail`'s
  shape and `vsoFail`'s `stack_log` and rate, which match by `BitVec.toNat_ofNat` below `2^64` and `keccak_depth`).

  **The stop** (`walkFail`). The disjunction, in program order, of every frozen callee contract's `Fail` at the
  Model state the run reaches that call in (`nextScalarsFail`, `readOodFail`, `VerifyBusBalanceFail`, `grindFail`,
  `dotRust`'s failure, `TableSumcheckFail`, `vkFail`, `ring_switch`'s `grindFail 13`, `ExtendClaimsFail`,
  `vsoFail`), and of `walk`'s own three Rust-only panics, each where the Model returns `none` and the Rust panics:
  `MEMORY_0`'s placement with no variables (`public_point[0]`, listing label 727), fewer than six table
  evaluations (`evaluations[OP_KECCAK]`, label 842), and a `KECCAK` row with fewer than `KECCAK_OUT + STATE_LANES`
  values (the slice at label 851). Every other bounds check of `walk` (`announced[..]`, `halves[..]`, `split_at`)
  is excluded by a callee's post (`NextScalarsC`'s length, `PowersC`'s), so it is not a `Fail`. The obligations
  that make `walkFail` unreachable on a decodable input are `Walk/Obligations/Bool.lean`'s.

  **The peak** (`walkP`): `seqP` of `walkCosts`, the callees' peaks and drifts in program order (a drift stays
  live under every later call, the transient part of a peak does not), with `walk`'s own buffers charged as one
  first entry (`walkOwnP`: every one of them live until it returns, so charging them before the first call
  over-charges and is sound). A callee the run does not reach is charged `0`, one whose peak does not depend on the
  stage's result is charged whether or not the stage before it succeeds.

  ## Main definitions

  * `walkT0`, `claimsOf`, `stackClaimsOf`, `vsoRegs`, `BuiltFor`
  * `tablePhaseFail`, `publicFail`, `keccakFail`, `walkFail`
  * `seqP`, `reserveB`, `pushesB`, `tableClaimsB`, `claimsB`
  * `stA` to `stE`: the run's stages, as the peak reads them
  * `walkOwnP`, `walkCosts`, `walkP`, `walkD`

  ## Main results

  * `verifyExecutionRust_eq`: `verify_execution`'s Model is `walk`'s run from `walkT0`
  * `seqP_le_sum`: the peak in program order is at most the sum of the peaks
  * `seqP_take_drop`: the drifts of a prefix and the peak of the rest fit the peak
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Contract
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Defs
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims
import Rv64mcFaithful.ProofF.Shared.Contracts.RingSwitch
import Rv64mc.Model.Walk

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (powersP buildLayoutP extendP ExtendClaimsFail capTo)
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then VerifyBusBalanceFail vbbP)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckFail tableSumcheckP)
open Rv64mc.ProofF.Keccak.VerifyKeccak (vkFail vkP)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail vsoP)

/-! ## The stages -/

/-- **The transcript `verify_execution` starts `walk` from**: `Transcript::new(proof, bytecode.fiat_shamir_iv,
public_input, true)`. -/
def walkT0 (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : Model.TState :=
  ⟨pf, Model.SpongeRust.new bc.fiatShamirIv pi, 0, 0, true, []⟩

theorem verifyExecutionRust_eq (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    Model.verifyExecutionRust bc pi pf = ((Model.walkRust bc pi).run (walkT0 bc pi pf)).map (·.1) := rfl

/-- **The column claims `walk` holds before the ring switch**: the bus's, the tables' evaluations', the public
input's two, and the Keccak output's (column `QKECCAK = 4`), as `Model.walkBodyRust` builds them. -/
def claimsOf (bus : Model.BusResultRust) (evs : List (List E × List E)) (pcs : List ColumnClaim)
    (ko : Model.KeccakOpenings) : List ColumnClaim :=
  bus.claims ++ Model.tableClaimsRust evs ++ pcs ++ ko.outputs.toList.map fun pw => (⟨4, pw.1, pw.2⟩ : ColumnClaim)

/-- **The stack claims `verify_stacked_opening` gets**: the ring switch's on `QKECCAK`'s placement, the claims on
the stack, the OOD sample's. -/
def stackClaimsOf (l : Model.LayoutRust) (q : Model.PlacementRust) (rw : Model.RingWeightRust) (rt : E)
    (claims : List ColumnClaim) (oodPoint : List E) (oodValue : E) : List (Model.StackWeightRust × E) :=
  (.placedRing q rw, rt) :: claims.filterMap (Model.onStackRust l) ++ [(.eq oodPoint, oodValue)]

/-- The two registers `vsoFail` reads at `walk`'s call: `stack_log` in `a2`, `log_inv_rate` in `a3`. -/
def vsoRegs (stackLog rate : Nat) : Reg → Word := fun r =>
  if r = .x12 then BitVec.ofNat 64 stackLog else if r = .x13 then BitVec.ofNat 64 rate else 0

/-- The constraints' count `walk` folds over the layout's tables (`Iter<Table>::fold`, its closure 2). -/
def nConstraintsOf (l : Model.LayoutRust) : Nat := (l.tables.map Model.TableRust.nConstraints).sum

/-- **A layout `build_layout` made** for a bytecode of `n` instructions, from six table rows. -/
def BuiltFor (n : Nat) (l : Model.LayoutRust) : Prop :=
  ∃ (lm : BitVec 64) (rows : List (BitVec 64)), rows.length = 6 ∧ Model.buildLayoutRust n lm rows = some l

/-! ## The stop -/

/-- **Step 4's panics** (`Model.tablePhaseRust`): the grind's, `dot`'s (the target; `dotRust` fails), and
`table_sumcheck`'s, each at the transcript the run reaches it with. -/
def tablePhaseFail (l : Model.LayoutRust) (bus : Model.BusResultRust) (t : Model.TState) : Prop :=
  let nC := nConstraintsOf l
  let bits := Model.grindingBitsRust (BitVec.ofNat 128 (nC + 3) - 1#128)
  grindFail bits t ∨ Then (Model.TM.grindCheck bits) t fun _ t => Then Model.TM.sample t fun xi t =>
    let xp := (Model.powersM (Model.limbs xi) (nC + 3)).map Model.ofLimbsW
    Model.dotRust (xp.drop nC) bus.totals = none ∨ ∃ target, Model.dotRust (xp.drop nC) bus.totals = some target ∧
      TableSumcheckFail l.tables l.tableLogHeights bus.forms (xp.drop nC) target t

/-- **Step 5's panic** (Rust-only): `MEMORY_0`'s placement exists with no variables, so `public_point[0]` is out of
bounds (label 727), where the Model returns `none`. -/
def publicFail (l : Model.LayoutRust) (t : Model.TState) : Prop :=
  Then Model.TM.sample t fun _ _ => ∃ m0, l.committed 0 = some m0 ∧ m0.variableCount = 0

/-- **Step 6's panics**: fewer than six evaluations (label 842) or a `KECCAK` row too short for its output lanes
(label 851), both Rust-only (the Model returns `none`), then `verify_keccak`'s at the layout's shape. -/
def keccakFail (l : Model.LayoutRust) (evs : List (List E × List E)) (t : Model.TState) : Prop :=
  evs.length ≤ Model.opKeccakRust ∨ ∃ pv, evs[Model.opKeccakRust]? = some pv ∧
    (pv.2.length < Model.keccakOutRust + Model.stateLanesRust ∨
      (Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length ∧
        vkFail l.keccak pv.1 ((pv.2.drop Model.keccakOutRust).take Model.stateLanesRust) t))

/-- **Where `walk` panics**, on the bytecode `bc`, the public input `pi` and the proof `pf`: some callee's `Fail`
(or a Rust-only panic of `walk`'s own) holds at the Model state `verify_execution`'s run reaches it in. -/
def walkFail (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : Prop :=
  let t0 := walkT0 bc pi pf
  nextScalarsFail 8 t0 ∨ Then (Model.announcedRust bc) t0 fun a t1 =>
    let l := a.1
    let rate := a.2.2.toNat
    nextScalarsFail 2 t1 ∨
    Then (Model.TM.commit (Model.stackShape l.stackLog rate).1 (Model.stackShape l.stackLog rate).2) t1
      fun root t2 =>
    readOodFail l.stackLog t2 ∨ Then (Model.readOodRust l.stackLog 15) t2 fun ood t3 =>
    VerifyBusBalanceFail l bc t3 ∨ Then (Model.verifyBusBalanceRust l bc) t3 fun bus t4 =>
    tablePhaseFail l bus t4 ∨ Then (Model.tablePhaseRust l bus) t4 fun evs t5 =>
    publicFail l t5 ∨ Then (Model.publicInputRust l pi) t5 fun pcs t6 =>
    keccakFail l evs t6 ∨ Then (Model.keccakPhaseRust l evs) t6 fun ko t7 =>
    grindFail 13 t7 ∨ Then (Model.ringSwitchRust ko.1.inputs.1 ko.1.inputs.2) t7 fun rs t8 =>
    ∃ q, l.committed 4 = some q ∧
      (ExtendClaimsFail (claimsOf bus evs pcs ko.1) l ∨
        vsoFail t8 root (stackClaimsOf l q rs.2 rs.1 (claimsOf bus evs pcs ko.1) ood.1 ood.2)
          (vsoRegs l.stackLog rate))

/-! ## The peak -/

/-- **The peak of a run of calls in program order**: each call's peak `P` above the top it starts at, its drift `D`
staying live under the calls after it. -/
def seqP : List (Nat × Nat) → Nat
  | [] => 0
  | (p, d) :: rest => max p (d + seqP rest)

/-- The peak in program order is at most the sum of the peaks, when no drift exceeds its peak. -/
theorem seqP_le_sum : ∀ cs : List (Nat × Nat), (∀ c ∈ cs, c.2 ≤ c.1) → seqP cs ≤ (cs.map (·.1)).sum
  | [], _ => by simp [seqP]
  | (p, d) :: rest, h => by
    have hd := h (p, d) (by simp)
    have ih := seqP_le_sum rest fun c hc => h c (by simp [hc])
    simp only [seqP, List.map_cons, List.sum_cons] at hd ih ⊢
    omega

/-- **A cut's budget in program order**: the drifts of the first `j` calls, then the peak of the rest, fit the peak
of the whole run. -/
theorem seqP_take_drop : ∀ (cs : List (Nat × Nat)) (j : Nat),
    ((cs.take j).map (·.2)).sum + seqP (cs.drop j) ≤ seqP cs
  | [], _ => by simp [seqP]
  | _ :: _, 0 => by simp
  | (p, d) :: rest, j + 1 => by
    have ih := seqP_take_drop rest j
    simp only [List.take_succ_cons, List.drop_succ_cons, List.map_cons, List.sum_cons, seqP] at ih ⊢
    omega

/-- **A `Vec` of `sz`-byte elements reserving `add` more** at capacity `cap` and length `len` (`do_reserve`'s rule):
the new buffer, if any. -/
def reserveB (sz cap len add : Nat) : Nat :=
  if len + add ≤ cap then 0 else alignSize (sz * max (max (2 * cap) (len + add)) 4)

/-- **`n` pushes** onto a `Vec` of `sz`-byte elements at capacity `cap`, length `len` (`grow_one`'s rule): every
buffer they allocate. -/
def pushesB (sz : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, cap, len =>
    if len < cap then pushesB sz n cap (len + 1)
    else alignSize (sz * max (2 * cap) 4) + pushesB sz n (max (2 * cap) 4) (len + 1)

/-- **Step 4's claims loop**: per table, the reserve for its values, then one cloned point per value; from the bus
claims' capacity `cap` (`4`, `VerifyBusBalancePost`) and length `len`. Every buffer, as if none were freed. -/
def tableClaimsB : List (List E × List E) → Nat → Nat → Nat
  | [], _, _ => 0
  | (pt, vs) :: rest, cap, len =>
    reserveB GenF.Layouts.ColumnClaim.byteSize cap len vs.length +
      vs.length * allocP (GenF.Layouts.E.byteSize * pt.length) +
      tableClaimsB rest (if len + vs.length ≤ cap then cap else max (max (2 * cap) (len + vs.length)) 4)
        (len + vs.length)

/-- The claims' capacity after step 4's loop. -/
def tableClaimsCap : List (List E × List E) → Nat → Nat → Nat
  | [], cap, _ => cap
  | (_, vs) :: rest, cap, len =>
    tableClaimsCap rest (if len + vs.length ≤ cap then cap else max (max (2 * cap) (len + vs.length)) 4)
      (len + vs.length)

/-- **The column claims' buffers `walk` allocates after the table phase**: step 4's loop, and the pushes of the
public input's two claims and the Keccak claim. -/
def claimsB (bus : Model.BusResultRust) (evs : List (List E × List E)) : Nat :=
  let n1 := bus.claims.length + (evs.map fun e => e.2.length).sum
  tableClaimsB evs 4 bus.claims.length +
    pushesB GenF.Layouts.ColumnClaim.byteSize 3 (tableClaimsCap evs 4 bus.claims.length) n1

/-! ### The run's stages, as the peak reads them -/

/-- Step 1's result: the layout, the table rows, the rate. -/
abbrev Announced := Model.LayoutRust × List (BitVec 64) × BitVec 64

/-- **Through step 1** (`announcedRust`). -/
def stA (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : Option (Announced × Model.TState) :=
  (Model.announcedRust bc).run (walkT0 bc pi pf)

/-- **Through step 3**: the root, the OOD sample, `verify_bus_balance`'s result. -/
def stB (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    Option (Announced × List (BitVec 8) × (List E × E) × Model.BusResultRust × Model.TState) :=
  (stA bc pi pf).bind fun x =>
    ((Model.TM.commit (Model.stackShape x.1.1.stackLog x.1.2.2.toNat).1
      (Model.stackShape x.1.1.stackLog x.1.2.2.toNat).2).run x.2).bind fun y =>
    ((Model.readOodRust x.1.1.stackLog 15).run y.2).bind fun z =>
    ((Model.verifyBusBalanceRust x.1.1 bc).run z.2).map fun w => (x.1, y.1, z.1, w.1, w.2)

/-- **Through step 4**: the tables' evaluations. -/
def stC (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    Option (Announced × List (BitVec 8) × (List E × E) × Model.BusResultRust × List (List E × List E) ×
      Model.TState) :=
  (stB bc pi pf).bind fun x =>
    ((Model.tablePhaseRust x.1.1 x.2.2.2.1).run x.2.2.2.2).map fun y =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1, y.1, y.2)

/-- **Through step 6**: the public input's claims and the Keccak openings. -/
def stD (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    Option (Announced × List (BitVec 8) × (List E × E) × Model.BusResultRust × List (List E × List E) ×
      List ColumnClaim × Model.KeccakOpenings × Model.TState) :=
  (stC bc pi pf).bind fun x =>
    ((Model.publicInputRust x.1.1 pi).run x.2.2.2.2.2).bind fun y =>
    ((Model.keccakPhaseRust x.1.1 x.2.2.2.2.1).run y.2).map fun z =>
      (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, y.1, z.1.1, z.2)

/-- **What `verify_stacked_opening` and `extend_desugared` are called with**, through step 7 and `QKECCAK`'s
placement: the layout, the rate, the column claims and the stack claims. -/
def stE (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) :
    Option (Model.LayoutRust × Nat × List ColumnClaim × List (Model.StackWeightRust × E)) :=
  (stD bc pi pf).bind fun x =>
    let ko := x.2.2.2.2.2.2.1
    ((Model.ringSwitchRust ko.inputs.1 ko.inputs.2).run x.2.2.2.2.2.2.2).bind fun y =>
    (x.1.1.committed 4).map fun q =>
      let claims := claimsOf x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 ko
      (x.1.1, x.1.2.2.toNat, claims, stackClaimsOf x.1.1 q y.1.2 y.1.1 claims x.2.2.1.1 x.2.2.1.2)

/-! ### The peak -/

/-- **`walk`'s own buffers**, every one charged as live until it returns: `table_rows` (48 bytes), the ring claim's
box, `public_point` and its two clones (`MEMORY_0`'s variables), the column claims' buffers (`claimsB`), and the
OOD claim's push onto the stack claims: `extend_desugared` leaves them at length `n = |stack claims| - 1` (the ring
claim and the claims on the stack) and capacity `capTo 1 n` (`ExtendClaimsPost`). -/
def walkOwnP (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : Nat :=
  alignSize 48 + alignSize GenF.Layouts.StackClaim.byteSize +
    ((stA bc pi pf).map fun x =>
      3 * allocP (GenF.Layouts.E.byteSize *
        (((x.1.1.committed 0).map Model.PlacementRust.variableCount).getD 0))).getD 0 +
    ((stC bc pi pf).map fun x => claimsB x.2.2.2.1 x.2.2.2.2.1).getD 0 +
    ((stE bc pi pf).map fun x =>
      pushesB GenF.Layouts.StackClaim.byteSize 1 (capTo 1 (x.2.2.2.length - 1)) (x.2.2.2.length - 1)).getD 0

/-- **The calls' peaks and drifts in program order**: `walk`'s own buffers, `next_scalars(8)`, `build_layout`,
`next_scalars(2)` (the root), `read_ood`, `verify_bus_balance`, `powers`, `table_sumcheck`, `verify_keccak`,
`ring_switch`, `extend_desugared` (from the box's capacity `1` and one claim), `verify_stacked_opening` (scoped:
drift `0`). A call is charged where the run reaches the stage before it (`powers` and `verify_keccak` a stage early,
which over-charges). -/
def walkCosts (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : List (Nat × Nat) :=
  let own := walkOwnP bc pi pf
  let ns2 := ((stA bc pi pf).map fun _ => collectP 2).getD 0
  let ood := ((stA bc pi pf).map fun x => readOodP x.1.1.stackLog).getD 0
  let vbb := ((stA bc pi pf).map fun x => vbbP x.1.1 bc).getD 0
  let pw := ((stB bc pi pf).map fun x => powersP (nConstraintsOf x.1.1 + 3)).getD 0
  let ts := ((stB bc pi pf).map fun x => tableSumcheckP x.1.1.tables x.1.1.tableLogHeights x.2.2.2.1.forms).getD 0
  let vk := ((stC bc pi pf).map fun x => vkP x.1.1.keccak.logSteps).getD 0
  let rsP := ((stD bc pi pf).map fun x => ringSwitchP x.2.2.2.2.2.2.1.inputs.2.length).getD 0
  let rsD := ((stD bc pi pf).map fun _ => ringSwitchD).getD 0
  let ext := ((stE bc pi pf).map fun x => extendP x.1 x.2.2.1 1 1).getD 0
  let vso := ((stE bc pi pf).map fun x => vsoP x.1.stackLog x.2.1 x.2.2.2).getD 0
  [(own, own), (collectP 8, collectP 8), (buildLayoutP, buildLayoutP), (ns2, ns2), (ood, ood), (vbb, vbb),
    (pw, pw), (ts, ts), (vk, vk), (rsP, rsD), (ext, ext), (vso, 0)]

/-- **`walk`'s peak** above the top it is entered with, on `bc`, `pi`, `pf`. -/
def walkP (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : Nat := seqP (walkCosts bc pi pf)

/-- **`walk`'s drift**, a bound: what it leaves live (`table_rows` and the bus result's `bytecode_point`) is at most
its peak, and the top never passes the entry's plus `walkP`. -/
def walkD (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) : Nat := walkP bc pi pf

/-- info: 'Rv64mc.ProofF.Walk.seqP_le_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seqP_le_sum

/-- info: 'Rv64mc.ProofF.Walk.seqP_take_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seqP_take_drop

end Rv64mc.ProofF.Walk

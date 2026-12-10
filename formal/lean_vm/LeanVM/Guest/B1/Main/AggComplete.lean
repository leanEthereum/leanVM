/-
  LeanVM.Guest.B1.Main.AggComplete

  `aggregate_claims`, completely: its body with the values its placement names pinned, and the
  honest words that satisfy it.
-/

module

public import LeanVM.Guest.B1.Main.AggLoops
public import LeanVM.Guest.B1.Main.Aggregate
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.aggregate_claims
public import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
import LeanVM.KernelRfl
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `aggregate_claims`, completely

A placed completeness proof (`Budget.BoundedWalk`) needs the valuation's words at the values its
path places: the `HeapBuf`s' pointers and sizes, the callees' arguments, results and guards, the
loads' pointers, and, for exactness, the grind's windows. `aggFnW` is `aggregate_claims` with these
values as more parameters (`AggPins`), so that a valuation its relation gives holds them, and
`aggW_iff` its condition (`AggW`, `vc`, then the kernel compares).

`aggW_complete`: on a memory holding the honest words (`AggMem`: the batching's hints, the pointer
tables, the absorbing rows, each a pointer to the thirteen cells of its sponge's state and its rate
cells (`aggRow`), the runs of the nonce's permutation and of the sumcheck's last state, the records
`[λ^(2c), bcClaimAt c]`, the sumcheck's point and the point plus one, the weights `bcWeightAt c`, the
claim at `defer_stmt`, the children's words, the window tables), an accepting batching satisfies
`AggW` at the honest pins (`aggPinsAt`), each `KECCAK` at the words of the cells it reads.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## The pinned body -/

/-- The words of `aggregate_claims`' pinned values, in the order of `aggFnW`'s parameters. -/
structure AggPins where
  msgs : E
  star : E
  fr : E
  cr : E
  az : E
  ab : E
  c0 : E
  o0 : E
  abd : E
  lam : E
  w : E
  pN : E
  win1 : E
  win2 : E
  win3 : E
  win4 : E
  win5 : E
  win0 : E
  q0 : E
  q1 : E
  q2 : E
  q3 : E
  q4 : E
  q5 : E
  lsq : E
  cz : E
  ch : E
  c1 : E
  o1 : E
  be : E
  run : E
  pt : E
  mp : E
  tf : E
  fin : E
  pt1 : E
  wz : E
  ws : E
  c2 : E
  o2 : E
  we : E
  nonce : E
  sa : E
  rq : E

/-- The pins as `aggFnW`'s last arguments. -/
def AggPins.vals (p : AggPins) : List E :=
  [p.msgs, p.star, p.fr, p.cr, p.az, p.ab, p.c0, p.o0, p.abd, p.lam, p.w, p.pN, p.win1, p.win2, p.win3,
    p.win4, p.win5, p.win0, p.q0, p.q1, p.q2, p.q3, p.q4, p.q5, p.lsq, p.cz, p.ch, p.c1, p.o1, p.be, p.run,
    p.pt, p.mp, p.tf, p.fin, p.pt1, p.wz, p.ws, p.c2, p.o2, p.we, p.nonce, p.sa, p.rq]

/-- The pinned values: the buffers (`bc_msgs`, `fresh_row`, `carried_row`, `absorb`, `bc_chain`,
`bc_point`, `bc_point1`, `bc_wsum`) and their sizes' words, the hint `bc_star_hint`, the loops'
guards and first indices, the last row, the nonce's permutation's challenge and proof of work, the
address of the nonce's permutation's run, the grind's windows and table pointers, `λ²`, the last
record, the sumcheck's arguments and results, the last weight, the nonce, the address of the seed's
run, the last row's pointer. -/
def aggPinVs : List V :=
  [.n (val% «aggregate_claims» "bc_msgs"),
    .n (val% «aggregate_claims» "bytecode_star"),
    .n (val% «aggregate_claims» "fresh_row"),
    .n (val% «aggregate_claims» "carried_row"),
    .n (val% «aggregate_claims» "absorb~5"),
    .n (val% «aggregate_claims» "absorb"),
    .n (val% «aggregate_claims» "s13#1"),
    .n (val% «aggregate_claims» "s13#2"),
    .n (val% «aggregate_claims» "absorbed"),
    .n (val% «aggregate_claims» "fs_perm.nxt[0]"),
    .n (val% «aggregate_claims» "fs_perm.nxt[1]"),
    .n (val% «aggregate_claims» "s26.i2:fs_ptr.s0#0"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s2#0"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s2#0[1]"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s2#0[2]"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s2#0[3]"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s2#0[4]"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s2#0[5]"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s7#0"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s8.u1.s2#2"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s8.u2.s2#2"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s8.u3.s2#2"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s8.u4.s2#2"),
    .n (val% «aggregate_claims» "s16.e.s2.i0:grind_check.s8.u5.s2#2"),
    .n (val% «aggregate_claims» "lam_sq"),
    .n (val% «aggregate_claims» "bc_chain~2"),
    .n (val% «aggregate_claims» "bc_chain"),
    .n (val% «aggregate_claims» "s22#1"),
    .n (val% «aggregate_claims» "s22#2"),
    .n (val% «aggregate_claims» "bc_end"),
    .n (val% «aggregate_claims» "bc_running@1"),
    .n (val% «aggregate_claims» "bc_point"),
    .n (val% «aggregate_claims» "s26#4"),
    .n (val% «aggregate_claims» "fs0"),
    .n (val% «aggregate_claims» "bc_running@2"),
    .n (val% «aggregate_claims» "bc_point1"),
    .n (val% «aggregate_claims» "bc_wsum~1"),
    .n (val% «aggregate_claims» "bc_wsum"),
    .n (val% «aggregate_claims» "s31#1"),
    .n (val% «aggregate_claims» "s31#2"),
    .n (val% «aggregate_claims» "s32#0"),
    .n (val% «aggregate_claims» "s16.e.s1#0"),
    .n (val% «aggregate_claims» "s11.i0:fs_store.s0.i0:fs_ptr.s0#0"),
    .n (val% «aggregate_claims» "sp")]

/-- A pinned value, by its place in `aggPinVs`. -/
def pv (i : ℕ) : V := aggPinVs.getD i default

/-- A parameter of `aggregate_claims`. -/
noncomputable def prm (i : ℕ) : V := (fn% «aggregate_claims»).params.getD i default

/-- `aggregate_claims` with its pinned values (`aggPinVs`) as more parameters. -/
noncomputable def aggFnW : Fn :=
  { fn% «aggregate_claims» with params := (fn% «aggregate_claims»).params ++ aggPinVs }

/-- One window of the inlined `grind_check` at the pinned window `x` and table pointer `q`: the
range check of `x` against `bound`, the table's word at `q = tabs·x`, given to `K`. -/
def GWinP (rd : Reader) (tabs bound x q : E) (K : E → Prop) : Prop :=
  ∃ y t1, LoadHolds rd x 0 t1 ∧ bound = x * y ∧ ∃ t2, LoadHolds rd y 0 t2 ∧ q = tabs * x ∧
    ∃ v, LoadHolds rd q 0 v ∧ K v

/-- **`grind_check(w, tabs, 2)` inlined, its windows and table pointers pinned**: the top window
`x0` of `7` bits, then `x5, …, x1` of `11`, the split of `w + 4·N`, then `K`. -/
def GrindP (rd : Reader) (tabs w x0 x5 x4 x3 x2 x1 q0 q1 q2 q3 q4 q5 : E) (K : Prop) : Prop :=
  GWinP rd tabs (word 9223372036854775983 0) x0 q0 fun v0 ↦ GWinP rd tabs (word 55834575010 0) x5 q1 fun v1 ↦
  GWinP rd tabs (word 55834575010 0) x4 q2 fun v2 ↦ GWinP rd tabs (word 55834575010 0) x3 q3 fun v3 ↦
  GWinP rd tabs (word 55834575010 0) x2 q4 fun v4 ↦ GWinP rd tabs (word 55834575010 0) x1 q5 fun v5 ↦
    IsInK ((w + gcHorner v0 v1 v2 v3 v4 v5 * word 4 0) * word 2 1) ∧
      IsInK (gcHorner v0 v1 v2 v3 v4 v5 * word 4 0) ∧ K

/-- The weights and the claim written: `w[0] = 0`, `aggregate_claims_loop2`, the final claim the
hint times the last weight, the point and the hint at `dst`. -/
def AggWP (rd : Reader) (ncg dst : E) (p : AggPins) (rets : List E) : Prop :=
  p.wz = ncg * gen ∧ LoadHolds rd p.ws 0 0 ∧ p.c2 = 1 + ncg ∧ p.o2 = 1 ∧ IsInK p.c2 ∧
    (p.c2 ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop2» [p.o2, ncg, p.fr, p.cr, p.pt1, p.ch, p.ws, p.lam] []) ∧
    p.we = p.ws * ncg ∧ ∃ x, LoadHolds rd p.we 0 x ∧ p.fin + p.star * x = 0 ∧
      DstV rd p.pt dst (LoadHolds rd dst 23 p.star ∧ [] = rets) 0 23

/-- The thirteen cells of the nonce's permutation's state `N` as `vc` writes its run, its first two
pinned: `λ` and the proof of work's cell. -/
def nonceRun (lam w : E) (N : KeccakState) : List E :=
  [lam, w, cellsOfState N false 2, cellsOfState N false 3, cellsOfState N false 4,
    cellsOfState N false 5, cellsOfState N false 6, cellsOfState N false 7, cellsOfState N false 8,
    cellsOfState N false 9, cellsOfState N false 10, cellsOfState N false 11, cellsOfState N false 12]

/-- After the grind: `λ²`, record `0` of `bc_chain`, `aggregate_claims_loop1`, the last record's
claim, the address of the nonce's permutation's run, `batch_sumcheck__L23` from it, the point plus
one, the weights. -/
def AggTP (rd : Reader) (ncg dst tabs : E) (p : AggPins) (N : KeccakState) (rets : List E) : Prop :=
  p.lsq = p.lam * p.lam ∧ p.cz = ncg * gen * (ncg * gen) ∧ LoadHolds rd p.ch 0 1 ∧
    LoadHolds rd p.ch 1 0 ∧ p.c1 = 1 + ncg ∧ p.o1 = 1 ∧ IsInK p.c1 ∧
    (p.c1 ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop1» [p.o1, ncg, p.ch, p.fr, p.cr, p.lsq, p.lam] []) ∧
    p.be = p.ch * (ncg * ncg) ∧ LoadHolds rd p.be 1 p.run ∧ IsInK p.pN ∧
    (∀ k < 13, ∀ w : E, rd (p.pN.limb 0 * addressOfIndex k) = some w → w = (nonceRun p.lam p.w N).getD k 0) ∧
    p.mp = p.msgs * gen ∧
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [p.pN, p.mp, p.run, p.pt, tabs] [p.tf, p.fin] ∧
    PtV rd p.pt p.pt1 (AggWP rd ncg dst p rets) 0 23

/-- The nonce's permutation's state `N`: its cell `0` the pinned `λ`, its cell `1` the pinned proof
of work's cell, the inlined grind on it, then the rest. -/
def AggNP (rd : Reader) (ncg dst tabs : E) (p : AggPins) (N : KeccakState) (rets : List E) : Prop :=
  p.lam = cellsOfState N false 0 ∧ p.w = cellsOfState N false 1 ∧
    GrindP rd tabs p.w p.win0 p.win5 p.win4 p.win3 p.win2 p.win1 p.q0 p.q1 p.q2 p.q3 p.q4 p.q5
      (AggTP rd ncg dst tabs p N rets)

/-- **`aggregate_claims`' condition, its values pinned.** -/
def AggW (rd : Reader) (ncg cpi cf cc dst tabs : E) (p : AggPins) (rets : List E) : Prop :=
  p.az = p9 (ncg * gen) ∧ IsInK p.sa ∧
  (∀ k < 13, ∀ w : E, rd (p.sa.limb 0 * addressOfIndex k) = some w → w = (cellsList seedState).getD k 0) ∧
  LoadHolds rd p.ab 0 p.sa ∧ LoadHolds rd p.ab 1 ncg ∧ LoadHolds rd p.ab 2 (word 0 1) ∧
    LoadHolds rd p.ab 3 0 ∧ LoadHolds rd p.ab 4 (word 0 1) ∧ LoadHolds rd p.ab 5 0 ∧
    LoadHolds rd p.ab 6 (word 0 1) ∧ LoadHolds rd p.ab 7 0 ∧ LoadHolds rd p.ab 8 (word 0 1) ∧
    p.c0 = 1 + ncg ∧ p.o0 = 1 ∧ IsInK p.c0 ∧
    (p.c0 ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop0» [p.o0, ncg, p.ab, cf, p.fr, cc, p.cr, cpi] []) ∧
    p.abd = p.ab * p9 ncg ∧ LoadHolds rd p.abd 0 p.rq ∧
  ∃ r0, LoadHolds rd p.abd 1 r0 ∧ ∃ r1, LoadHolds rd p.abd 2 r1 ∧
  ∃ r2, LoadHolds rd p.abd 3 r2 ∧ ∃ r3, LoadHolds rd p.abd 4 r3 ∧
  ∃ r4, LoadHolds rd p.abd 5 r4 ∧ ∃ r5, LoadHolds rd p.abd 6 r5 ∧
  ∃ r6, LoadHolds rd p.abd 7 r6 ∧ ∃ r7, LoadHolds rd p.abd 8 r7 ∧
  PermFrom rd p.rq [r0, r1, r2, r3, r4, r5, r6, r7] none fun R ↦
    LoadHolds rd p.msgs 0 p.nonce ∧
    AggNP rd ncg dst tabs p (keccakF1600 (stateOfCells (cells13
      (tagRate [(p.nonce, dsPowNonce)] ++ capOf R)) false)) rets

/-- **`aggregate_claims`' body, its values pinned, is its condition.** -/
theorem aggW_iff (rd : Reader) (ncg cpi cf cc dst tabs : E) (p : AggPins) (rets : List E) :
    aggFnW.Sem (coreProgram.Rel rd) rd ([ncg, cpi, cf, cc, dst, tabs] ++ p.vals) rets ↔
      AggW rd ncg cpi cf cc dst tabs p rets := by
  simp only [AggPins.vals, List.cons_append, List.nil_append]
  unfold aggFnW aggPinVs
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-- **A valuation of the pinned body**: the parameters, the body, the pins. -/
theorem aggW_val {C : CallRel} {rd : Reader} {args : List E} {p : AggPins} {rets : List E}
    (h : aggFnW.Sem C rd (args ++ p.vals) rets) :
    ∃ σ : Val, (fn% «aggregate_claims»).params.map σ = args ∧ aggPinVs.map σ = p.vals ∧
      Stmt.HoldsList C rd σ (fn% «aggregate_claims»).body False (· = rets) := by
  obtain ⟨σ, hp, hh⟩ := h
  have hl : ((fn% «aggregate_claims»).params.map σ).length = args.length := by
    have := congrArg List.length hp
    simp only [aggFnW, List.map_append, List.length_append, AggPins.vals, aggPinVs, List.length_map,
      List.length_cons, List.length_nil] at this
    simpa using by omega
  simp only [aggFnW, List.map_append] at hp
  obtain ⟨h1, h2⟩ := List.append_inj hp hl
  exact ⟨σ, h1, h2, hh⟩

/-! ## The honest words -/

/-- The batching's challenge `λ`: the challenge of the hinted nonce's permutation. -/
def lamA (cs : List ChildClaims) (h : BatchingHints) : E := challengeOf (aggN cs h.lambdaGrindNonce)

/-- The running claim after `c` children. -/
def bcClaimAt (cs : List ChildClaims) (h : BatchingHints) (c : ℕ) : E :=
  sumE (List.zipWith (fun c l ↦ l.1 * c.freshClaim.bytecodeValue + l.2 * c.carriedClaim.bytecodeValue)
    (cs.take c) (Batch.lambdaPowers (lamA cs h) c))

/-- The running weight after `c` children, at the sumcheck's point. -/
def bcWeightAt (cs : List ChildClaims) (h : BatchingHints) (c : ℕ) : E :=
  sumE (List.zipWith (fun c l ↦ l.1 * eqEval c.freshClaim.bytecodePoint (aggRun cs h).1.1 +
    l.2 * eqEval c.carriedClaim.bytecodePoint (aggRun cs h).1.1) (cs.take c)
    (Batch.lambdaPowers (lamA cs h) c))

/-- The claim `aggregate_claims` writes: the sumcheck's point, the hinted value. -/
def aggOut (cs : List ChildClaims) (h : BatchingHints) : BytecodeClaim :=
  ⟨(aggRun cs h).1.1, h.finalBytecodeValue⟩

/-- `aggregate_claims`' `HeapBuf` sizes, in allocation order. -/
def aggSizes (m : ℕ) : List ℕ := [47, m, m, 9 * (m + 1), 2 * (m + 1), 23, 23, m + 1]

/-- The buffers' first words, from `b0`. -/
def axLf (b0 : ℕ) : ℕ := b0 + 47
def axLc (m b0 : ℕ) : ℕ := axLf b0 + m
def axAbs (m b0 : ℕ) : ℕ := axLc m b0 + m
def axCh (m b0 : ℕ) : ℕ := axAbs m b0 + 9 * (m + 1)
def axPt (m b0 : ℕ) : ℕ := axCh m b0 + 2 * (m + 1)
def axPt1 (m b0 : ℕ) : ℕ := axPt m b0 + 23
def axW (m b0 : ℕ) : ℕ := axPt1 m b0 + 23

/-- The honest proof of work's cell: the nonce's permutation's lanes `2`, `3`. -/
def powA (cs : List ChildClaims) (h : BatchingHints) : E := powCell (aggN cs h.lambdaGrindNonce)

/-- **The honest pins**, the buffers from `b0`: `λ`, the proof of work's cell and its windows, the
sumcheck's claims, the rows' pointers `tk` (the seed's run's address `tk 0`), the addresses of the
nonce's permutation's run `pN` and of the sumcheck's last run `tf`. -/
def aggPinsAt (m b0 : ℕ) (cs : List ChildClaims) (h : BatchingHints) (tabs : E) (tk : ℕ → E)
    (pN tf : E) : AggPins where
  msgs := gen ^ b0
  star := h.finalBytecodeValue
  fr := gen ^ axLf b0
  cr := gen ^ axLc m b0
  az := gen ^ (9 * (m + 1))
  ab := gen ^ axAbs m b0
  c0 := 1 + gen ^ m
  o0 := 1
  abd := gen ^ axAbs m b0 * gen ^ (9 * m)
  lam := lamA cs h
  w := powA cs h
  pN := pN
  win1 := gen ^ (gcV 2 (powA cs h) 5 % 2 ^ 11)
  win2 := gen ^ (gcV 2 (powA cs h) 4 % 2 ^ 11)
  win3 := gen ^ (gcV 2 (powA cs h) 3 % 2 ^ 11)
  win4 := gen ^ (gcV 2 (powA cs h) 2 % 2 ^ 11)
  win5 := gen ^ (gcV 2 (powA cs h) 1 % 2 ^ 11)
  win0 := gen ^ gcV 2 (powA cs h) 0
  q0 := tabs * gen ^ gcV 2 (powA cs h) 0
  q1 := tabs * gen ^ (gcV 2 (powA cs h) 1 % 2 ^ 11)
  q2 := tabs * gen ^ (gcV 2 (powA cs h) 2 % 2 ^ 11)
  q3 := tabs * gen ^ (gcV 2 (powA cs h) 3 % 2 ^ 11)
  q4 := tabs * gen ^ (gcV 2 (powA cs h) 4 % 2 ^ 11)
  q5 := tabs * gen ^ (gcV 2 (powA cs h) 5 % 2 ^ 11)
  lsq := lamA cs h * lamA cs h
  cz := gen ^ (2 * (m + 1))
  ch := gen ^ axCh m b0
  c1 := 1 + gen ^ m
  o1 := 1
  be := gen ^ axCh m b0 * gen ^ (2 * m)
  run := bcClaimAt cs h m
  pt := gen ^ axPt m b0
  mp := gen ^ b0 * gen
  tf := tf
  fin := (aggRun cs h).1.2
  pt1 := gen ^ axPt1 m b0
  wz := gen ^ (m + 1)
  ws := gen ^ axW m b0
  c2 := 1 + gen ^ m
  o2 := 1
  we := gen ^ axW m b0 * gen ^ m
  nonce := h.lambdaGrindNonce
  sa := tk 0
  rq := tk m

/-- The batching's sponge after the count and the first `c` children's words, as row `c` of the
absorbing table holds it. -/
def aggRow (cs : List ChildClaims) (c : ℕ) : Fs :=
  aggS0.absorbAll (Batch.childCountCells cs.length ++ (cs.take c).flatMap Batch.childCells) dsObserve

/-- **What the memory holds for `aggregate_claims`** at the buffers from `b0`: the hints, the
pointer tables, the absorbing rows (`aggRow`, each a pointer `tk c` to the thirteen cells of its
state, then its rate cells), the nonce's permutation's run at `pN`, a run of the sumcheck's last state
at `tf`, the records, the point and the point plus one, the weights, the claim at `dst`, the
children's words. -/
structure AggMem (rd : Reader) (m b0 : ℕ) (cpi cf cc dst : E) (cs : List ChildClaims) (h : BatchingHints)
    (tk : ℕ → E) (pN tf : E) : Prop where
  msgs : ReadsAt rd (gen ^ b0) (h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun g ↦ [g.1, g.2])
  lf : ∀ c < m, LoadHolds rd (gen ^ axLf b0 * gen ^ c) 0 (cf * gen ^ (24 * c))
  lc : ∀ c < m, LoadHolds rd (gen ^ axLc m b0 * gen ^ c) 0 (cc * gen ^ (24 * c))
  rows : ∀ c ≤ m, LoadHolds rd (gen ^ axAbs m b0 * gen ^ (9 * c)) 0 (tk c) ∧
    ReadsAt rd (tk c) (cellsList (aggRow cs c).state) ∧
    ReadsAt rd (gen ^ axAbs m b0 * gen ^ (9 * c) * gen) (rateOf (aggRow cs c).pend)
  nonce : ReadsAt rd pN (cellsList (aggN cs h.lambdaGrindNonce))
  fin : StateAt rd tf (aggRun cs h).2.state
  chain : ∀ c ≤ m, ReadsAt rd (gen ^ axCh m b0 * gen ^ (2 * c)) [lamA cs h ^ (2 * c), bcClaimAt cs h c]
  pt : ReadsAt rd (gen ^ axPt m b0) (aggRun cs h).1.1
  pt1 : ReadsAt rd (gen ^ axPt1 m b0) ((aggRun cs h).1.1.map (1 + ·))
  ws : ∀ c ≤ m, LoadHolds rd (gen ^ axW m b0 * gen ^ c) 0 (bcWeightAt cs h c)
  dst : ReadsAt rd dst (aggOut cs h).toWords
  kids : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c]

/-! ## Bookkeeping -/

theorem bcClaimAt_zero (cs : List ChildClaims) (h : BatchingHints) : bcClaimAt cs h 0 = 0 := by
  simp [bcClaimAt, sumE, Batch.lambdaPowers]

theorem bcClaimAt_succ {cs : List ChildClaims} {h : BatchingHints} {c : ℕ} (hc : c < cs.length) :
    bcClaimAt cs h (c + 1) = bcClaimAt cs h c + lamA cs h ^ (2 * c) *
      (cs[c].freshClaim.bytecodeValue + lamA cs h * cs[c].carriedClaim.bytecodeValue) := by
  simp only [bcClaimAt, lambdaPowers_eq]
  rw [zip_prefix _ _ _ hc]
  ring

theorem bcWeightAt_zero (cs : List ChildClaims) (h : BatchingHints) : bcWeightAt cs h 0 = 0 := by
  simp [bcWeightAt, sumE, Batch.lambdaPowers]

theorem bcWeightAt_succ {cs : List ChildClaims} {h : BatchingHints} {c : ℕ} (hc : c < cs.length) :
    bcWeightAt cs h (c + 1) = bcWeightAt cs h c + lamA cs h ^ (2 * c) *
      (eqEval cs[c].freshClaim.bytecodePoint (aggRun cs h).1.1 +
        lamA cs h * eqEval cs[c].carriedClaim.bytecodePoint (aggRun cs h).1.1) := by
  simp only [bcWeightAt, lambdaPowers_eq]
  rw [zip_prefix _ _ _ hc]
  ring

theorem aggLam_fst {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    (aggLam cs h.lambdaGrindNonce).1 = Batch.lambdaPowers (lamA cs h) m := by
  rw [aggLam, hcl]
  rfl

theorem bcClaimAt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    bcClaimAt cs h m = Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1 := by
  rw [bcClaimAt, aggLam_fst hcl h, List.take_of_length_le (by omega)]
  rfl

theorem bcWeightAt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    bcWeightAt cs h m =
      Batch.batchedBytecodeWeight cs (aggLam cs h.lambdaGrindNonce).1 (aggRun cs h).1.1 := by
  rw [bcWeightAt, aggLam_fst hcl h, List.take_of_length_le (by omega)]
  rfl

/-- The claim an accepting batching writes, its proof of work and its final check. -/
theorem batch_out {cs : List ChildClaims} {h : BatchingHints} {out : BytecodeClaim}
    (hb : Batch.batchCore cs h = some out) :
    out = aggOut cs h ∧
      powOk Batch.batchLambdaGrindBits (Keccak.lane (aggN cs h.lambdaGrindNonce) 2) = true ∧
      (aggRun cs h).1.2 = h.finalBytecodeValue *
        Batch.batchedBytecodeWeight cs (aggLam cs h.lambdaGrindNonce).1 (aggRun cs h).1.1 := by
  rw [batch_fs] at hb
  split at hb
  · rename_i hp
    split at hb
    · rename_i hc
      exact ⟨(Option.some.inj hb).symm, hp, hc⟩
    · exact absurd hb (by simp)
  · exact absurd hb (by simp)

theorem eqFold_cons (a b : E) (u v : List E) (k n : ℕ) (e : E) :
    eqFold (a :: u) (b :: v) (k + 1) n e = eqFold u v k n e := by
  rw [eqFold, eqFold, List.range'_succ_left, List.foldl_map]
  rfl

theorem eqEval_fold : ∀ (u r : List E) (e : E), u.length = r.length →
    (List.zipWith (fun x z ↦ 1 + x + z) u r).foldl (· * ·) e = eqFold u (r.map (1 + ·)) 0 u.length e
  | [], [], _, _ => rfl
  | a :: u, b :: r, e, hl => by
    have ih := eqEval_fold u r (e * (1 + a + b)) (by simpa using hl)
    rw [List.zipWith_cons_cons, List.foldl_cons, ih]
    have e1 : eqFold (a :: u) ((1 + b) :: r.map (1 + ·)) 0 (u.length + 1) e =
        eqFold (a :: u) ((1 + b) :: r.map (1 + ·)) 1 u.length (e * (a + (1 + b))) := rfl
    rw [List.length_cons, List.map_cons, e1, eqFold_cons, show (1 : E) + a + b = a + (1 + b) by ring]
  | [], _ :: _, _, hl | _ :: _, [], _, hl => by simp at hl

/-- **`eqProd` at the point plus one is `eqEval`.** -/
theorem eqProd_eq {u r : List E} (hl : u.length = r.length) (h0 : u ≠ []) :
    eqProd u (r.map (1 + ·)) = eqEval u r := by
  obtain ⟨n, hn⟩ : ∃ n, u.length = n + 1 := ⟨u.length - 1, by have := List.length_pos_of_ne_nil h0; omega⟩
  rw [eqEval, eqEval_fold u r 1 hl, eqProd, hn, Nat.add_sub_cancel]
  have e1 : eqFold u (r.map (1 + ·)) 0 (n + 1) 1 =
      eqFold u (r.map (1 + ·)) 1 n (1 * (u.getD 0 0 + (r.map (1 + ·)).getD 0 0)) := rfl
  rw [e1, one_mul]

theorem readsAt_tail {rd : Reader} {p x : E} {xs : List E} (h : ReadsAt rd p (x :: xs)) : ReadsAt rd (p * gen) xs :=
  fun k hk => by
    rw [← pow_one gen, loadHolds_mul_gen_pow]
    have hk' : 1 + k < (x :: xs).length := by simp; omega
    have := h (1 + k) hk'
    rwa [show (x :: xs)[1 + k]'hk' = xs[k] by simp [Nat.add_comm]] at this

/-- **The point plus one, completely**: from `k`, `n` coordinates `rs` at `pt` and `1 +` them at
`pt1`, then `K`. -/
theorem ptV_complete {rd : Reader} {pt pt1 : E} {rs : List E} {K : Prop} (hK : K) :
    ∀ {n k : ℕ}, (∀ j < n, LoadHolds rd pt (k + j) (rs.getD (k + j) 0) ∧
      LoadHolds rd pt1 (k + j) (1 + rs.getD (k + j) 0)) → PtV rd pt pt1 K k n
  | 0, _, _ => hK
  | n + 1, k, hl => by
    obtain ⟨h1, h2⟩ := hl 0 (by omega)
    exact ⟨_, h1, h2, ptV_complete hK fun j hj => by
      have := hl (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this⟩

/-- **The words copied, completely**: from `k`, `n` words `rs` at `pt` and at `dst`, then `K`. -/
theorem dstV_complete {rd : Reader} {pt dst : E} {rs : List E} {K : Prop} (hK : K) :
    ∀ {n k : ℕ}, (∀ j < n, LoadHolds rd pt (k + j) (rs.getD (k + j) 0) ∧
      LoadHolds rd dst (k + j) (rs.getD (k + j) 0)) → DstV rd pt dst K k n
  | 0, _, _ => hK
  | n + 1, k, hl => by
    obtain ⟨h1, h2⟩ := hl 0 (by omega)
    exact ⟨_, h1, h2, dstV_complete hK fun j hj => by
      have := hl (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this⟩

/-! ## The grind -/

theorem gcW_two : gcW 2 = 5 := by decide

theorem gcTop_two : gcTop 2 = 7 := by decide

/-- One Horner step of the honest windows. -/
theorem gc_step (w : E) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 5) :
    eOfNat (gcV 2 w (i - 1)) * word 2048 0 + eOfNat (gcV 2 w i % 2 ^ 11) = eOfNat (gcV 2 w i) := by
  have hp := gcV_pred (b := 2) w h1 (by rw [gcW_two]; exact h2)
  have h64 : 2 ^ 11 * gcV 2 w (i - 1) < 2 ^ 64 := by
    rw [hp]; exact lt_of_le_of_lt (Nat.mul_div_le _ _) (gcV_lt w _)
  rw [horner_step h64 (Nat.mod_lt _ (by positivity)), hp, Nat.div_add_mod]

/-- **The inlined grind, completely**: on a word whose low limb's two low bits are zero, its honest
windows, the range checks met and the window tables at `tabs`. -/
theorem grindP_complete {rd : Reader}
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    {tabs w : E} (ht : WinTabs rd tabs) (hlow : (w.limb 0).lane.toNat % 2 ^ 2 = 0) {K : Prop} (hK : K) :
    GrindP rd tabs w (gen ^ gcV 2 w 0) (gen ^ (gcV 2 w 1 % 2 ^ 11)) (gen ^ (gcV 2 w 2 % 2 ^ 11))
      (gen ^ (gcV 2 w 3 % 2 ^ 11)) (gen ^ (gcV 2 w 4 % 2 ^ 11)) (gen ^ (gcV 2 w 5 % 2 ^ 11))
      (tabs * gen ^ gcV 2 w 0) (tabs * gen ^ (gcV 2 w 1 % 2 ^ 11)) (tabs * gen ^ (gcV 2 w 2 % 2 ^ 11))
      (tabs * gen ^ (gcV 2 w 3 % 2 ^ 11)) (tabs * gen ^ (gcV 2 w 4 % 2 ^ 11))
      (tabs * gen ^ (gcV 2 w 5 % 2 ^ 11)) K := by
  have h0 : gcV 2 w 0 < 2 ^ 7 := by
    have := gcV_zero_lt (b := 2) (by rw [gcW_two, gcTop_two]) w; rwa [gcTop_two] at this
  have win : ∀ {v e : ℕ}, v ≤ 11 → e < 2 ^ v → ∀ {K' : E → Prop}, K' (eOfNat e) →
      GWinP rd tabs (wBound v) (gen ^ e) (tabs * gen ^ e) K' := by
    intro v e hv he K' hk
    obtain ⟨y, t1, t2, r1, r2, r3⟩ := hrc v hv e he
    exact ⟨y, t1, r1, r2, t2, r3, rfl, _, winTab_load ht (lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) hv)), hk⟩
  have m11 : ∀ i, gcV 2 w i % 2 ^ 11 < 2 ^ 11 := fun i => Nat.mod_lt _ (by positivity)
  rw [GrindP, ← wBound_7, ← wBound_11]
  refine win (by omega) h0 (win le_rfl (m11 1) (win le_rfl (m11 2) (win le_rfl (m11 3)
    (win le_rfl (m11 4) (win le_rfl (m11 5) ?_)))))
  have hH : gcHorner (eOfNat (gcV 2 w 0)) (eOfNat (gcV 2 w 1 % 2 ^ 11)) (eOfNat (gcV 2 w 2 % 2 ^ 11))
      (eOfNat (gcV 2 w 3 % 2 ^ 11)) (eOfNat (gcV 2 w 4 % 2 ^ 11)) (eOfNat (gcV 2 w 5 % 2 ^ 11)) =
      eOfNat (gcV 2 w 5) := by
    rw [gcHorner, gc_step w (i := 1) le_rfl (by omega), gc_step w (i := 2) (by omega) (by omega),
      gc_step w (i := 3) (by omega) (by omega), gc_step w (i := 4) (by omega) (by omega),
      gc_step w (i := 5) (by omega) le_rfl]
  have hVW : 2 ^ 2 * gcV 2 w 5 = kToNat (w.limb 0) := by
    have : gcV 2 w 5 = kToNat (w.limb 0) / 2 ^ 2 := by unfold gcV; rw [gcW_two]
    rw [this]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hlow)
  have hL : eOfNat (gcV 2 w 5) * word 4 0 = ofK (w.limb 0) := by
    rw [word_eOfNat, mul_comm, show (4 : ℕ) = 2 ^ 2 by norm_num,
      eOfNat_two_pow_mul (by rw [hVW]; exact kToNat_lt _), hVW, eOfNat, ofBits_kToNat]
  have hsp := (split_iff w (ofK (w.limb 0))).mpr rfl
  rw [hH, hL, word_y_inv]
  exact ⟨hsp.2, hsp.1, hK⟩

/-! ## The condition, completely -/

theorem readsAt_prefix {rd : Reader} {p : E} {xs ys : List E} (h : ReadsAt rd p (xs ++ ys)) : ReadsAt rd p xs :=
  fun k hk => by
    have := h k (by simp; omega)
    rwa [List.getElem_append_left hk] at this

theorem isInK_one_add (m : ℕ) : IsInK (1 + gen ^ m) := by
  have := isInK_add (gen_pow_isInK 0) (gen_pow_isInK m); rwa [pow_zero] at this

theorem getD_map0 {α : Type} {l : List α} (f : α → E) {c : ℕ} (hc : c < l.length) :
    (l.map f).getD c 0 = f l[c] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]

theorem getD_mapL {α : Type} {l : List α} (f : α → List E) {c : ℕ} (hc : c < l.length) :
    (l.map f).getD c [] = f l[c] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]

theorem aggMem_kids {rd : Reader} {m b0 : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    {cpi cf cc dst : E} {tk : ℕ → E} {pN tf : E} (hmem : AggMem rd m b0 cpi cf cc dst cs h tk pN tf) :
    (∀ c (hc : c < m), ChildWordsAt rd cpi cf cc c (cs[c]'(by omega))) ∧
    (∀ c (hc : c < m), ReadsAt rd (cf * gen ^ (24 * c))
      ((cs[c]'(by omega)).freshClaim.bytecodePoint ++ [(cs[c]'(by omega)).freshClaim.bytecodeValue])) ∧
    (∀ c (hc : c < m), ReadsAt rd (cc * gen ^ (24 * c))
      ((cs[c]'(by omega)).carriedClaim.bytecodePoint ++ [(cs[c]'(by omega)).carriedClaim.bytecodeValue])) ∧
    (∀ c (hc : c < m), (cs[c]'(by omega)).freshClaim.bytecodePoint.length = 23) ∧
    (∀ c (hc : c < m), (cs[c]'(by omega)).carriedClaim.bytecodePoint.length = 23) :=
  ⟨fun c hc => hmem.kids c (by omega), fun c hc => (hmem.kids c (by omega)).2.2.2.2.1,
    fun c hc => (hmem.kids c (by omega)).2.2.2.2.2, fun c hc => (hmem.kids c (by omega)).1,
    fun c hc => (hmem.kids c (by omega)).2.1⟩

variable {rd : Reader} {m b0 : ℕ} {cs : List ChildClaims} {h : BatchingHints} {cpi cf cc dst tabs : E} {tk : ℕ → E}
  {pN tf : E}

/-- **The rows' sponges**: each the one before after its child's words. -/
theorem aggRow_succ {c : ℕ} (hc : c < cs.length) (hw : ChildWordsAt rd cpi cf cc c cs[c]) :
    aggRow cs (c + 1) = (aggRow cs c).absorbAll (l25Words rd cpi cf cc (gen ^ c)) dsObserve := by
  obtain ⟨-, -, -, -, hw'⟩ := kid_words hw
  rw [aggRow, aggRow, List.take_succ_eq_append_getElem hc, List.flatMap_append, List.flatMap_singleton,
    ← List.append_assoc, absorbAll_append, hw']

/-- Every row's sponge has four scalars waiting. -/
theorem aggRow_pend (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c]) :
    ∀ c ≤ cs.length, (aggRow cs c).pend.length = 4
  | 0, _ => by rw [aggRow, List.take_zero, List.flatMap_nil, List.append_nil, absorb_head]; rfl
  | c + 1, hc => by
    rw [aggRow_succ (by omega) (hcw c (by omega)), l25Words_eq, absorb_blocks rfl dsObserve
      (aggRow_pend hcw c (by omega)) (fun bl hbl ↦ by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbl
        simp [l25Blk])]
    rfl

/-- **`aggregate_claims_loop0` at the honest pins.** -/
theorem agg_l25 (hm0 : 0 < m) (hcl : cs.length = m) (hmem : AggMem rd m b0 cpi cf cc dst cs h tk pN tf) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop0»
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi] [] := by
  obtain ⟨K, hfw, hcw, hfl, hcl'⟩ := aggMem_kids hcl hmem
  refine l25_complete hm0 (st := aggRow cs) (fun c hc k hk => ?_) (fun c hc k hk => ?_)
    (fun c hc k hk => ?_) hmem.lf hmem.lc
    (fun c hc => ⟨tk c, (hmem.rows c hc).1, (hmem.rows c hc).2.1, (hmem.rows c hc).2.2⟩)
    (fun c hc => aggRow_pend hmem.kids c (by omega))
    (fun c hc => aggRow_succ (by omega) (hmem.kids c (by omega)))
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨_, (K c hc).2.2.1⟩
    · exact ⟨_, (K c hc).2.2.2.1⟩
  · exact ⟨_, readsAt_load (hfw c hc) (by simp [hfl c hc]; omega)⟩
  · exact ⟨_, readsAt_load (hcw c hc) (by simp [hcl' c hc]; omega)⟩

/-- **`aggregate_claims_loop1` at the honest pins.** -/
theorem agg_l26 (hm0 : 0 < m) (hcl : cs.length = m) (hmem : AggMem rd m b0 cpi cf cc dst cs h tk pN tf) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop1»
      [1, gen ^ m, gen ^ axCh m b0, gen ^ axLf b0, gen ^ axLc m b0, lamA cs h * lamA cs h, lamA cs h] [] := by
  obtain ⟨-, hfw, hcw, hfl, hcl'⟩ := aggMem_kids hcl hmem
  exact l26_complete (pf := fun c => cf * gen ^ (24 * c)) (pc := fun c => cc * gen ^ (24 * c))
      (fv := fun c => (cs.map fun cc => cc.freshClaim.bytecodeValue).getD c 0)
      (cv := fun c => (cs.map fun cc => cc.carriedClaim.bytecodeValue).getD c 0)
      (P := fun c => lamA cs h ^ (2 * c)) (A := bcClaimAt cs h) hm0 hmem.lf hmem.lc
      (fun c hc => by
        have := readsAt_load (hfw c hc) (k := 23) (by simp [hfl c hc])
        rwa [List.getD_append_right _ _ _ _ (by rw [hfl c hc]), hfl c hc, Nat.sub_self, List.getD_cons_zero,
          ← getD_map0 (fun cc : ChildClaims => cc.freshClaim.bytecodeValue) (by omega)] at this)
      (fun c hc => by
        have := readsAt_load (hcw c hc) (k := 23) (by simp [hcl' c hc])
        rwa [List.getD_append_right _ _ _ _ (by rw [hcl' c hc]), hcl' c hc, Nat.sub_self, List.getD_cons_zero,
          ← getD_map0 (fun cc : ChildClaims => cc.carriedClaim.bytecodeValue) (by omega)] at this)
      hmem.chain (fun c _ => by rw [show 2 * (c + 1) = 2 * c + 2 by ring, pow_add, pow_two])
      (fun c hc => by
        rw [bcClaimAt_succ (by omega), getD_map0 _ (by omega), getD_map0 _ (by omega)])

/-- **`batch_sumcheck__L23` at the honest pins**: from the nonce's permutation's run, returning
the run of its last state. -/
theorem agg_bs (hcl : cs.length = m) (hrl : h.sumcheckMessages.length = 23)
    (hmem : AggMem rd m b0 cpi cf cc dst cs h tk pN tf) :
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [pN, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs]
      [tf, (aggRun cs h).1.2] := by
  rw [bcClaimAt_last hcl]
  exact bs_complete hrl (msgs := gen ^ b0 * gen) (point := gen ^ axPt m b0) (tabs := tabs)
    (ptrAt_of_reads hmem.nonce) (readsAt_tail hmem.msgs) hmem.pt hmem.fin

/-- **`aggregate_claims_loop2` at the honest pins.** -/
theorem agg_l27 (hm0 : 0 < m) (hcl : cs.length = m) (hrl : h.sumcheckMessages.length = 23)
    (hmem : AggMem rd m b0 cpi cf cc dst cs h tk pN tf) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop2»
      [1, gen ^ m, gen ^ axLf b0, gen ^ axLc m b0, gen ^ axPt1 m b0, gen ^ axCh m b0, gen ^ axW m b0, lamA cs h] [] := by
  obtain ⟨-, hfw, hcw, hfl, hcl'⟩ := aggMem_kids hcl hmem
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  refine l27_complete (pf := fun c => cf * gen ^ (24 * c)) (pc := fun c => cc * gen ^ (24 * c))
    (fp := fun c => (cs.map fun cc => cc.freshClaim.bytecodePoint).getD c [])
    (cp := fun c => (cs.map fun cc => cc.carriedClaim.bytecodePoint).getD c [])
    (P := fun c => lamA cs h ^ (2 * c)) (W := bcWeightAt cs h) hm0 hmem.pt1 (by simp [hrs])
    hmem.lf hmem.lc (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => readsAt_load (hmem.chain c (by omega)) (k := 0) (by simp)) hmem.ws (fun c hc => ?_)
  · rw [getD_mapL _ (by omega)]
    exact ⟨hfl c hc, readsAt_prefix (hfw c hc)⟩
  · rw [getD_mapL _ (by omega)]
    exact ⟨hcl' c hc, readsAt_prefix (hcw c hc)⟩
  · rw [bcWeightAt_succ (by omega), getD_mapL _ (by omega), getD_mapL _ (by omega),
      eqProd_eq (by rw [hfl c hc, hrs]) (List.ne_nil_of_length_pos (by rw [hfl c hc]; omega)),
      eqProd_eq (by rw [hcl' c hc, hrs]) (List.ne_nil_of_length_pos (by rw [hcl' c hc]; omega))]


/-- The nonce's permutation as `vc` writes it: the nonce's cells over the rate and the cells
`8..12` of the state the last row's permutation writes, `Fs.nonceState`. -/
theorem nonce_perm (s : Fs) (hp : s.pend.length = 4) (n : E) :
    keccakF1600 (stateOfCells (cells13 (tagRate [(n, dsPowNonce)] ++ capOf (keccakF1600
      (stateOfCells (cells13 (rateOf s.pend ++ capOf s.state)) false)))) false) = s.nonceState n := by
  have ha : s.absorb n dsPowNonce = ⟨s.perm, [(n, dsPowNonce)]⟩ := by
    simp [Fs.absorb, hp, rateScalars]
  show permOf (tagRate [(n, dsPowNonce)] ++ capOf (permOf (rateOf s.pend ++ capOf s.state))) = _
  rw [permOf_carried, tagRate_eq _ (by simp), Fs.nonceState, ha]
  exact permOf_carried _ _

/-- The nonce's run at the honest `λ` and proof of work's cell is the state's cells. -/
theorem nonceRun_eq (N : KeccakState) : nonceRun (challengeOf N) (powCell N) N = cellsList N := by
  rw [← cellsOfState_zero, ← cellsOfState_one]
  rfl

/-- **`aggregate_claims`' pinned condition, completely**: on `m ≥ 1` children of an accepting
batching, a memory holding the honest words (`AggMem`), the range checks met and the window tables
at `tabs`, at the honest pins. -/
theorem aggW_complete {rd : Reader} {m b0 : ℕ} (hm0 : 0 < m)
    {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints} (hrl : h.sumcheckMessages.length = 23)
    {out : BytecodeClaim} (hb : Batch.batchCore cs h = some out) {cpi cf cc dst tabs : E} {tk : ℕ → E}
    {pN tf : E} (hmem : AggMem rd m b0 cpi cf cc dst cs h tk pN tf)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd tabs) :
    AggW rd (gen ^ m) cpi cf cc dst tabs (aggPinsAt m b0 cs h tabs tk pN tf) [] := by
  obtain ⟨-, hpow, hfin⟩ := batch_out hb
  rw [show Batch.batchLambdaGrindBits = 2 by decide, powOk, decide_eq_true_eq] at hpow
  have e : (powA cs h).limb 0 = K.ofLane (Keccak.lane (aggN cs h.lambdaGrindNonce) 2) := rfl
  have hlow : ((powA cs h).limb 0).lane.toNat % 2 ^ 2 = 0 := by
    rw [e]
    generalize Keccak.lane (aggN cs h.lambdaGrindNonce) 2 = x at hpow ⊢
    exact hpow
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  -- row 0: the seed's run, the count and three zeros
  obtain ⟨r00, s0, rate0⟩ := hmem.rows 0 (by omega)
  rw [Nat.mul_zero, pow_zero, mul_one] at r00 rate0
  have hrow0 : aggRow cs 0 = ⟨Batch.batchSeed, [gen ^ m, 0, 0, 0].map (·, dsObserve)⟩ := by
    rw [aggRow, List.take_zero, List.flatMap_nil, List.append_nil, hcl, absorb_head]
  have hr0 : rateOf ([gen ^ m, 0, 0, 0].map (·, dsObserve)) =
      [gen ^ m, word 0 1, 0, word 0 1, 0, word 0 1, 0, word 0 1] := by
    rw [rateOf_four _ _ rfl]; rfl
  rw [hrow0, hr0] at rate0
  rw [hrow0, ← seedState_eq] at s0
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := loads8 rate0
  -- row `m`: the last sponge
  obtain ⟨rmm, sm, ratem⟩ := hmem.rows m le_rfl
  have hrowm : aggRow cs m = aggAbs cs := by
    rw [aggRow, List.take_of_length_le (by omega)]
    rfl
  rw [hrowm] at sm ratem
  have hp4 : (aggAbs cs).pend.length = 4 := by rw [← hrowm]; exact aggRow_pend hmem.kids m (by omega)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hr⟩ : ∃ r0 r1 r2 r3 r4 r5 r6 r7,
      rateOf (aggAbs cs).pend = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    have hrl8 : (rateOf (aggAbs cs).pend).length = 8 := by simp [rateOf]
    match rateOf (aggAbs cs).pend, hrl8 with
    | [r0, r1, r2, r3, r4, r5, r6, r7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hr] at ratem
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := loads8 ratem
  have hN : keccakF1600 (stateOfCells (cells13 (tagRate [(h.lambdaGrindNonce, dsPowNonce)] ++
      capOf (keccakF1600 (stateOfCells (cells13 ([r0, r1, r2, r3, r4, r5, r6, r7] ++
        capOf (aggAbs cs).state)) false)))) false) = aggN cs h.lambdaGrindNonce := by
    rw [← hr]; exact nonce_perm (aggAbs cs) hp4 _
  -- the records, the weights, the point
  have C0 := hmem.chain 0 (by omega)
  rw [Nat.mul_zero, pow_zero, mul_one, pow_zero, bcClaimAt_zero] at C0
  have W0 := hmem.ws 0 (by omega)
  rw [pow_zero, mul_one, bcWeightAt_zero] at W0
  have Pt : ∀ j < 23, LoadHolds rd (gen ^ axPt m b0) (0 + j) ((aggRun cs h).1.1.getD (0 + j) 0) ∧
      LoadHolds rd (gen ^ axPt1 m b0) (0 + j) (1 + (aggRun cs h).1.1.getD (0 + j) 0) := fun j hj => by
    refine ⟨readsAt_load hmem.pt (by omega), ?_⟩
    have := readsAt_load hmem.pt1 (k := 0 + j) (by simp; omega)
    rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← List.getD_eq_getElem] at this
  have hK0 := isInK_one_add m
  have hdl : (aggOut cs h).toWords.length = 24 := by
    simp only [aggOut, BytecodeClaim.toWords, List.length_append, hrs, List.length_singleton]
  have Dst : ∀ j < 23, LoadHolds rd dst (0 + j) ((aggRun cs h).1.1.getD (0 + j) 0) := fun j hj => by
    have := readsAt_load hmem.dst (k := 0 + j) (by rw [hdl]; omega)
    simp only [aggOut, BytecodeClaim.toWords] at this
    rwa [List.getD_append _ _ _ _ (by rw [hrs]; omega)] at this
  have D23 : LoadHolds rd dst 23 h.finalBytecodeValue := by
    have := readsAt_load hmem.dst (k := 23) (by rw [hdl]; omega)
    simp only [aggOut, BytecodeClaim.toWords] at this
    rwa [List.getD_append_right _ _ _ _ (by rw [hrs]), hrs, Nat.sub_self, List.getD_cons_zero] at this
  -- after the grind
  have hTP : AggTP rd (gen ^ m) dst tabs (aggPinsAt m b0 cs h tabs tk pN tf) (aggN cs h.lambdaGrindNonce) [] := by
    refine ⟨rfl, by show gen ^ (2 * (m + 1)) = gen ^ m * gen * (gen ^ m * gen); rw [← pow_succ, ← pow_add, two_mul],
      C0 0 (by simp), C0 1 (by simp), rfl, rfl, hK0, fun _ => ?_,
      by show gen ^ axCh m b0 * gen ^ (2 * m) = gen ^ axCh m b0 * (gen ^ m * gen ^ m); rw [two_mul, pow_add],
      ?_, (hmem.nonce 0 (by simp [cellsList])).1, ?_, rfl, ?_, ptV_complete ?_ Pt⟩
    · exact agg_l26 hm0 hcl hmem
    · exact readsAt_load (hmem.chain m le_rfl) (k := 1) (by simp)
    · have hc := cells_of_reads hmem.nonce
      rwa [← nonceRun_eq] at hc
    · exact agg_bs hcl hrl hmem
    · refine ⟨pow_succ gen m, W0, rfl, rfl, hK0, fun _ => ?_, rfl, _, hmem.ws m le_rfl, ?_,
        dstV_complete (rs := (aggRun cs h).1.1) ⟨D23, rfl⟩ fun j hj => ⟨(Pt j hj).1, Dst j hj⟩⟩
      · exact agg_l27 hm0 hcl hrl hmem
      · show (aggRun cs h).1.2 + h.finalBytecodeValue * bcWeightAt cs h m = 0
        rw [hfin, bcWeightAt_last hcl, e_add_self]
  have hNP : AggNP rd (gen ^ m) dst tabs (aggPinsAt m b0 cs h tabs tk pN tf) (aggN cs h.lambdaGrindNonce) [] :=
    ⟨(cellsOfState_zero _).symm, (cellsOfState_one _).symm, grindP_complete hrc ht hlow hTP⟩
  refine ⟨?_, (s0 0 (by simp [cellsList])).1, cells_of_reads s0, r00, a1, a2, a3, a4, a5, a6, a7, a8,
    rfl, rfl, hK0, fun _ => agg_l25 hm0 hcl hmem, ?_, rmm, r0, b1, r1, b2, r2, b3, r3, b4, r4, b5, r5, b6,
    r6, b7, r7, b8, permFrom_of_reads sm ⟨readsAt_load hmem.msgs (k := 0) (by simp), ?_⟩⟩
  · show gen ^ (9 * (m + 1)) = p9 (gen ^ m * gen)
    rw [p9_eq, ← pow_succ, ← pow_mul, Nat.mul_comm]
  · show gen ^ axAbs m b0 * gen ^ (9 * m) = gen ^ axAbs m b0 * p9 (gen ^ m)
    rw [p9_eq, ← pow_mul, Nat.mul_comm]
  · exact (congrArg (fun N ↦ AggNP rd (gen ^ m) dst tabs (aggPinsAt m b0 cs h tabs tk pN tf) N []) hN).mpr hNP

end
end LeanVM.Guest.B1.Main

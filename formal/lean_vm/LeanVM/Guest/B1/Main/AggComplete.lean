/-
  LeanVM.Guest.B1.Main.AggComplete

  `aggregate_claims`, completely, at the free reader: its body with the values its placement names
  pinned, and the honest words that satisfy it.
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

`aggW_complete`: at the free reader, on a memory holding the honest words (`AggMem`: the
batching's hints, the pointer tables, the absorbing rows `absRow` with any tokens, the records
`[λ^(2c), bcClaimAt c]`, the sumcheck's point and the point plus one, the weights `bcWeightAt c`, the
claim at `defer_stmt`, the children's words, the window tables), an accepting batching satisfies
`AggW` at the honest pins (`aggPinsAt`). A token nothing stores is `0`.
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
  tk : E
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
  r0 : E
  r1 : E
  r2 : E
  r3 : E
  r4 : E
  r5 : E
  r6 : E
  r7 : E
  rc : E
  rp : E

/-- The pins as `aggFnW`'s last arguments. -/
def AggPins.vals (p : AggPins) : List E :=
  [p.msgs, p.star, p.fr, p.cr, p.az, p.ab, p.c0, p.o0, p.abd, p.lam, p.w, p.tk, p.win1, p.win2, p.win3, p.win4,
    p.win5, p.win0, p.q0, p.q1, p.q2, p.q3, p.q4, p.q5, p.lsq, p.cz, p.ch, p.c1, p.o1, p.be, p.run, p.pt, p.mp,
    p.tf, p.fin, p.pt1, p.wz, p.ws, p.c2, p.o2, p.we, p.nonce, p.r0, p.r1, p.r2, p.r3, p.r4, p.r5, p.r6, p.r7, p.rc,
    p.rp]

/-- The pinned values: the buffers (`bc_msgs`, `fresh_row`, `carried_row`, `absorb`, `bc_chain`,
`bc_point`, `bc_point1`, `bc_wsum`) and their sizes' words, the hint `bc_star_hint`, the loops'
guards and first indices, the last row, the nonce's permutation's words, the grind's windows and
table pointers, `λ²`, the last record, the sumcheck's arguments and results, the last weight. -/
def aggPinVs : List V :=
  [.n (val% «aggregate_claims» "bc_msgs"), .n (val% «aggregate_claims» "bytecode_star"),
    .n (val% «aggregate_claims» "fresh_row"), .n (val% «aggregate_claims» "carried_row"),
    .n (val% «aggregate_claims» "absorb~5"), .n (val% «aggregate_claims» "absorb"),
    .n (val% «aggregate_claims» "s13#1"), .n (val% «aggregate_claims» "s13#2"),
    .n (val% «aggregate_claims» "absorbed"), .n (val% «aggregate_claims» "fs_perm.nxt[0]"),
    .n (val% «aggregate_claims» "fs_perm.nxt[1]"),
    .n (val% «aggregate_claims» "s17.e.s1.i1:fs_absorb_nonce.s1.i0:fs_perm.s0#0[2]"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s2#0"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s2#0[1]"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s2#0[2]"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s2#0[3]"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s2#0[4]"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s2#0[5]"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s7#0"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s8.u1.s2#2"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s8.u2.s2#2"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s8.u3.s2#2"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s8.u4.s2#2"),
    .n (val% «aggregate_claims» "s17.e.s2.i0:grind_check.s8.u5.s2#2"),
    .n (val% «aggregate_claims» "lam_sq"), .n (val% «aggregate_claims» "bc_chain~2"),
    .n (val% «aggregate_claims» "bc_chain"), .n (val% «aggregate_claims» "s23#1"),
    .n (val% «aggregate_claims» "s23#2"), .n (val% «aggregate_claims» "bc_end"),
    .n (val% «aggregate_claims» "bc_running@1"), .n (val% «aggregate_claims» "bc_point"),
    .n (val% «aggregate_claims» "s27#3"), .n (val% «aggregate_claims» "fs0"),
    .n (val% «aggregate_claims» "bc_running@2"), .n (val% «aggregate_claims» "bc_point1"),
    .n (val% «aggregate_claims» "bc_wsum~1"), .n (val% «aggregate_claims» "bc_wsum"),
    .n (val% «aggregate_claims» "s32#1"), .n (val% «aggregate_claims» "s32#2"),
    .n (val% «aggregate_claims» "s33#0"), .n (val% «aggregate_claims» "s17.e.s0#0"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#0"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#1"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#2"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#3"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#4"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#5"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#6"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s1#7"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s0#0"),
    .n (val% «aggregate_claims» "s16.i0:fs_perm_pending.s0#0[1]")]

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
  ∃ y t1, LoadHolds rd.read x 0 t1 ∧ bound = x * y ∧ ∃ t2, LoadHolds rd.read y 0 t2 ∧ q = tabs * x ∧
    ∃ v, LoadHolds rd.read q 0 v ∧ K v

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
  p.wz = ncg * gen ∧ LoadHolds rd.read p.ws 0 0 ∧ p.c2 = 1 + ncg ∧ p.o2 = 1 ∧ IsInK p.c2 ∧
    (p.c2 ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop2» [p.o2, ncg, p.fr, p.cr, p.pt1, p.ch, p.ws, p.lam] []) ∧
    p.we = p.ws * ncg ∧ ∃ x, LoadHolds rd.read p.we 0 x ∧ p.fin + p.star * x = 0 ∧
      DstV rd p.pt dst (LoadHolds rd.read dst 23 p.star ∧ [] = rets) 0 23

/-- After the grind: `λ²`, record `0` of `bc_chain`, `aggregate_claims_loop1`, the last record's
claim, `batch_sumcheck__L23`, the point plus one, the weights. -/
def AggTP (rd : Reader) (ncg dst tabs : E) (p : AggPins) (rets : List E) : Prop :=
  p.lsq = p.lam * p.lam ∧ p.cz = ncg * gen * (ncg * gen) ∧ LoadHolds rd.read p.ch 0 1 ∧
    LoadHolds rd.read p.ch 1 0 ∧ p.c1 = 1 + ncg ∧ p.o1 = 1 ∧ IsInK p.c1 ∧
    (p.c1 ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop1» [p.o1, ncg, p.ch, p.fr, p.cr, p.lsq, p.lam] []) ∧
    p.be = p.ch * (ncg * ncg) ∧ LoadHolds rd.read p.be 1 p.run ∧ p.mp = p.msgs * gen ∧
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [p.tk, p.mp, p.run, p.pt, tabs] [p.tf, p.fin] ∧
    PtV rd p.pt p.pt1 (AggWP rd ncg dst p rets) 0 23

/-- **`aggregate_claims`' condition, its values pinned.** -/
def AggW (rd : Reader) (ncg cpi cf cc dst tabs : E) (p : AggPins) (rets : List E) : Prop :=
  3 ≤ 3 ∧ ∃ c d t, SeedV rd seedMsgs c d t ∧ p.az = p9 (ncg * gen) ∧
  LoadHolds rd.read p.ab 0 t ∧ LoadHolds rd.read p.ab 1 ncg ∧ LoadHolds rd.read p.ab 2 (word 0 1) ∧
    LoadHolds rd.read p.ab 3 0 ∧ LoadHolds rd.read p.ab 4 (word 0 1) ∧ LoadHolds rd.read p.ab 5 0 ∧
    LoadHolds rd.read p.ab 6 (word 0 1) ∧ LoadHolds rd.read p.ab 7 0 ∧ LoadHolds rd.read p.ab 8 (word 0 1) ∧
    p.c0 = 1 + ncg ∧ p.o0 = 1 ∧ IsInK p.c0 ∧
    (p.c0 ≠ 0 → coreProgram.Rel rd fn_idx% «aggregate_claims_loop0» [p.o0, ncg, p.ab, cf, p.fr, cc, p.cr, cpi] []) ∧
    p.abd = p.ab * p9 ncg ∧
  ∃ t0, LoadHolds rd.read p.abd 0 t0 ∧
  LoadHolds rd.read p.abd 1 p.r0 ∧ LoadHolds rd.read p.abd 2 p.r1 ∧
  LoadHolds rd.read p.abd 3 p.r2 ∧ LoadHolds rd.read p.abd 4 p.r3 ∧
  LoadHolds rd.read p.abd 5 p.r4 ∧ LoadHolds rd.read p.abd 6 p.r5 ∧
  LoadHolds rd.read p.abd 7 p.r6 ∧ LoadHolds rd.read p.abd 8 p.r7 ∧
  3 ≤ 3 ∧ ∃ t1, PermV rd [p.r0, p.r1, p.r2, p.r3, p.r4, p.r5, p.r6, p.r7, 0] t0 p.rc p.rp t1 ∧
  ∃ n, LoadHolds rd.read p.msgs 0 n ∧ p.nonce = n ∧ 3 ≤ 3 ∧
    PermV rd [p.nonce, word 0 4, 0, 0, 0, 0, 0, 0, 0] t1 p.lam p.w p.tk ∧
    GrindP rd tabs p.w p.win0 p.win5 p.win4 p.win3 p.win2 p.win1 p.q0 p.q1 p.q2 p.q3 p.q4 p.q5
      (AggTP rd ncg dst tabs p rets)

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

/-- Child `c`'s carried claim's words. -/
def cwOf (cs : List ChildClaims) (c : ℕ) : List E := (cs.map fun cc ↦ cc.carriedClaim.toWords).getD c []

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
sumcheck's claims; a token nothing stores `0`. -/
def aggPinsAt (m b0 : ℕ) (cs : List ChildClaims) (h : BatchingHints) (tabs : E) : AggPins where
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
  tk := 0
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
  tf := 0
  fin := (aggRun cs h).1.2
  pt1 := gen ^ axPt1 m b0
  wz := gen ^ (m + 1)
  ws := gen ^ axW m b0
  c2 := 1 + gen ^ m
  o2 := 1
  we := gen ^ axW m b0 * gen ^ m
  nonce := h.lambdaGrindNonce
  r0 := (absRate m (cwOf cs) m).getD 0 0
  r1 := (absRate m (cwOf cs) m).getD 1 0
  r2 := (absRate m (cwOf cs) m).getD 2 0
  r3 := (absRate m (cwOf cs) m).getD 3 0
  r4 := (absRate m (cwOf cs) m).getD 4 0
  r5 := (absRate m (cwOf cs) m).getD 5 0
  r6 := (absRate m (cwOf cs) m).getD 6 0
  r7 := (absRate m (cwOf cs) m).getD 7 0
  rc := challengeOf (aggAbs cs).perm
  rp := powCell (aggAbs cs).perm

/-- **What the memory holds for `aggregate_claims`** at the buffers from `b0`: the hints, the
pointer tables, the absorbing rows (tokens `tk`), the records, the point and the point plus one,
the weights, the claim at `dst`, the children's words. -/
structure AggMem (rd : Reader) (m b0 : ℕ) (cpi cf cc dst : E) (cs : List ChildClaims) (h : BatchingHints)
    (tk : ℕ → E) : Prop where
  msgs : ReadsAt rd (gen ^ b0) (h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun g ↦ [g.1, g.2])
  lf : ∀ c < m, LoadHolds rd (gen ^ axLf b0 * gen ^ c) 0 (cf * gen ^ (24 * c))
  lc : ∀ c < m, LoadHolds rd (gen ^ axLc m b0 * gen ^ c) 0 (cc * gen ^ (24 * c))
  rows : ∀ c ≤ m, ReadsAt rd (gen ^ axAbs m b0 * gen ^ (9 * c)) (absRow m (cwOf cs) tk c)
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
    ∀ {n k : ℕ}, (∀ j < n, LoadHolds rd.read pt (k + j) (rs.getD (k + j) 0) ∧
      LoadHolds rd.read pt1 (k + j) (1 + rs.getD (k + j) 0)) → PtV rd pt pt1 K k n
  | 0, _, _ => hK
  | n + 1, k, hl => by
    obtain ⟨h1, h2⟩ := hl 0 (by omega)
    exact ⟨_, h1, h2, ptV_complete hK fun j hj => by
      have := hl (j + 1) (by omega); rwa [show k + (j + 1) = k + 1 + j by omega] at this⟩

/-- **The words copied, completely**: from `k`, `n` words `rs` at `pt` and at `dst`, then `K`. -/
theorem dstV_complete {rd : Reader} {pt dst : E} {rs : List E} {K : Prop} (hK : K) :
    ∀ {n k : ℕ}, (∀ j < n, LoadHolds rd.read pt (k + j) (rs.getD (k + j) 0) ∧
      LoadHolds rd.read dst (k + j) (rs.getD (k + j) 0)) → DstV rd pt dst K k n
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
    {cpi cf cc dst : E} {tk : ℕ → E} (hmem : AggMem rd m b0 cpi cf cc dst cs h tk) :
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

/-- **`aggregate_claims_loop0` at the honest pins**, at the free reader. -/
theorem agg_l25 (hf : rd.free = true) (hm0 : 0 < m) (hcl : cs.length = m) (hmem : AggMem rd m b0 cpi cf cc dst cs h tk) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop0»
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi] [] := by
  obtain ⟨K, hfw, hcw, hfl, hcl'⟩ := aggMem_kids hcl hmem
  refine l25_complete hf hm0 (cw := cwOf cs) (tk := tk) (fun c hc k hk => ?_) (fun c hc k hk => ?_)
    (fun c hc => ?_) hmem.lf hmem.lc hmem.rows
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨_, (K c hc).2.2.1⟩
    · exact ⟨_, (K c hc).2.2.2.1⟩
  · exact ⟨_, readsAt_load (hfw c hc) (by simp [hfl c hc]; omega)⟩
  · rw [cwOf, getD_mapL _ (by omega)]
    exact ⟨by simp [BytecodeClaim.toWords, hcl' c hc], hcw c hc⟩

/-- **`aggregate_claims_loop1` at the honest pins.** -/
theorem agg_l26 (hm0 : 0 < m) (hcl : cs.length = m) (hmem : AggMem rd m b0 cpi cf cc dst cs h tk) :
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

/-- **`batch_sumcheck__L23` at the honest pins**, at the free reader. -/
theorem agg_bs (hf : rd.free = true) (hcl : cs.length = m) (hrl : h.sumcheckMessages.length = 23)
    (hmem : AggMem rd m b0 cpi cf cc dst cs h tk) :
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs]
      [0, (aggRun cs h).1.2] := by
  have hbs := bs_complete hf hrl (msgs := gen ^ b0 * gen) (point := gen ^ axPt m b0)
    (claim := Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1) (t := 0) (tabs := tabs) (t' := 0)
    (aggLam cs h.lambdaGrindNonce).2 (readsAt_tail hmem.msgs) hmem.pt
  show coreProgram.Rel rd _ [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs] [0, (aggRun cs h).1.2]
  rw [bcClaimAt_last hcl]
  exact hbs

/-- **`aggregate_claims_loop2` at the honest pins.** -/
theorem agg_l27 (hm0 : 0 < m) (hcl : cs.length = m) (hrl : h.sumcheckMessages.length = 23)
    (hmem : AggMem rd m b0 cpi cf cc dst cs h tk) :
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


/-- **`aggregate_claims`' pinned condition, completely**: at the free reader, on `m ≥ 1` children
of an accepting batching, a memory holding the honest words (`AggMem`), the range checks met and
the window tables at `tabs`, at the honest pins. -/
theorem aggW_complete {rd : Reader} (hf : rd.free = true) {m b0 : ℕ} (hm0 : 0 < m)
    {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints} (hrl : h.sumcheckMessages.length = 23)
    {out : BytecodeClaim} (hb : Batch.batchCore cs h = some out) {cpi cf cc dst tabs : E} {tk : ℕ → E}
    (hmem : AggMem rd m b0 cpi cf cc dst cs h tk)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd tabs) :
    AggW rd (gen ^ m) cpi cf cc dst tabs (aggPinsAt m b0 cs h tabs) [] := by
  obtain ⟨-, hpow, hfin⟩ := batch_out hb
  rw [show Batch.batchLambdaGrindBits = 2 by decide, powOk, decide_eq_true_eq] at hpow
  have e : (powA cs h).limb 0 = K.ofLane (Keccak.lane (aggN cs h.lambdaGrindNonce) 2) := rfl
  have hlow : ((powA cs h).limb 0).lane.toNat % 2 ^ 2 = 0 := by
    rw [e]
    generalize Keccak.lane (aggN cs h.lambdaGrindNonce) 2 = x at hpow ⊢
    exact hpow
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  -- the rows, records and weights
  have L0 : ∀ k < 9, LoadHolds rd.read (gen ^ axAbs m b0) k ((absRow m (cwOf cs) tk 0).getD k 0) := fun k hk => by
    have := hmem.rows 0 (by omega)
    rw [Nat.mul_zero, pow_zero, mul_one] at this
    exact readsAt_load this (by rw [absRow_length]; exact hk)
  have Lm : ∀ k < 9, LoadHolds rd.read (gen ^ axAbs m b0 * gen ^ (9 * m)) k ((absRow m (cwOf cs) tk m).getD k 0) :=
    fun k hk => readsAt_load (hmem.rows m le_rfl) (by rw [absRow_length]; exact hk)
  have C0 := hmem.chain 0 (by omega)
  rw [Nat.mul_zero, pow_zero, mul_one, pow_zero, bcClaimAt_zero] at C0
  have W0 := hmem.ws 0 (by omega)
  rw [pow_zero, mul_one, bcWeightAt_zero] at W0
  have Pt : ∀ j < 23, LoadHolds rd.read (gen ^ axPt m b0) (0 + j) ((aggRun cs h).1.1.getD (0 + j) 0) ∧
      LoadHolds rd.read (gen ^ axPt1 m b0) (0 + j) (1 + (aggRun cs h).1.1.getD (0 + j) 0) := fun j hj => by
    refine ⟨readsAt_load hmem.pt (by omega), ?_⟩
    have := readsAt_load hmem.pt1 (k := 0 + j) (by simp; omega)
    rwa [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← List.getD_eq_getElem] at this
  have hK0 := isInK_one_add m
  have hdl : (aggOut cs h).toWords.length = 24 := by
    simp only [aggOut, BytecodeClaim.toWords, List.length_append, hrs, List.length_singleton]
  have Dst : ∀ j < 23, LoadHolds rd.read dst (0 + j) ((aggRun cs h).1.1.getD (0 + j) 0) := fun j hj => by
    have := readsAt_load hmem.dst (k := 0 + j) (by rw [hdl]; omega)
    simp only [aggOut, BytecodeClaim.toWords] at this
    rwa [List.getD_append _ _ _ _ (by rw [hrs]; omega)] at this
  have D23 : LoadHolds rd.read dst 23 h.finalBytecodeValue := by
    have := readsAt_load hmem.dst (k := 23) (by rw [hdl]; omega)
    simp only [aggOut, BytecodeClaim.toWords] at this
    rwa [List.getD_append_right _ _ _ _ (by rw [hrs]), hrs, Nat.sub_self, List.getD_cons_zero] at this
  -- after the grind
  have hTP : AggTP rd (gen ^ m) dst tabs (aggPinsAt m b0 cs h tabs) [] := by
    refine ⟨rfl, by show gen ^ (2 * (m + 1)) = gen ^ m * gen * (gen ^ m * gen); rw [← pow_succ, ← pow_add, two_mul], C0 0 (by simp), C0 1 (by simp), rfl, rfl, hK0,
      fun _ => ?_, by show gen ^ axCh m b0 * gen ^ (2 * m) = gen ^ axCh m b0 * (gen ^ m * gen ^ m); rw [two_mul, pow_add], ?_, rfl, ?_, ptV_complete ?_ Pt⟩
    · exact agg_l26 hm0 hcl hmem
    · exact readsAt_load (hmem.chain m le_rfl) (k := 1) (by simp)
    · exact agg_bs hf hcl hrl hmem
    · refine ⟨pow_succ gen m, W0, rfl, rfl, hK0, fun _ => ?_, rfl, _, hmem.ws m le_rfl, ?_,
        dstV_complete (rs := (aggRun cs h).1.1) ⟨D23, rfl⟩ fun j hj => ⟨(Pt j hj).1, Dst j hj⟩⟩
      · exact agg_l27 hm0 hcl hrl hmem
      · show (aggRun cs h).1.2 + h.finalBytecodeValue * bcWeightAt cs h m = 0
        rw [hfin, bcWeightAt_last hcl, e_add_self]

  refine ⟨le_rfl, 0, 0, tk 0, Or.inl hf, ?_, L0 0 (by omega), L0 1 (by omega), L0 2 (by omega),
    L0 3 (by omega), L0 4 (by omega), L0 5 (by omega), L0 6 (by omega), L0 7 (by omega), L0 8 (by omega),
    rfl, rfl, hK0, fun _ => ?_, ?_, _, Lm 0 (by omega), Lm 1 (by omega), Lm 2 (by omega), Lm 3 (by omega),
    Lm 4 (by omega), Lm 5 (by omega), Lm 6 (by omega), Lm 7 (by omega), Lm 8 (by omega), le_rfl,
    0, Or.inl hf, _, readsAt_load hmem.msgs (k := 0) (by simp), rfl, le_rfl, Or.inl hf,
    grindP_complete hrc ht hlow hTP⟩
  · show gen ^ (9 * (m + 1)) = p9 (gen ^ m * gen)
    rw [p9_eq, ← pow_succ, ← pow_mul, Nat.mul_comm]
  · exact agg_l25 hf hm0 hcl hmem
  · show gen ^ axAbs m b0 * gen ^ (9 * m) = gen ^ axAbs m b0 * p9 (gen ^ m)
    rw [p9_eq, ← pow_mul, Nat.mul_comm]

end
end LeanVM.Guest.B1.Main

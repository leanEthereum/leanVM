/-
  LeanVM.Guest.B1.Main.AggAtTB

  `aggregate_claims` complete, placed, within a bound before the memory (`CompleteAtDTBR`), its tree
  of honest shape, at the free reader.
-/

module

public import LeanVM.Guest.B1.Main.AggComplete
public import LeanVM.Guest.Budget.BoundedWalk
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.B1.Main.BatchPops
import LeanVM.Guest.B1.Bits.GrindWin
import LeanVM.Guest.Memory.SizeTotal
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.aggregate_claims
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl

/-!
# `aggregate_claims`, placed and bounded

At `fp`, `aggregate_claims` allocates from `b0 = fp + fs fn_idx% «aggregate_claims»` its buffers
(`aggSizes`), holding `aggConts` (the absorbing rows with the tokens `tk`); its callees
`aggregate_claims_loop0`, `aggregate_claims_loop1`, `batch_sumcheck__L23`, `aggregate_claims_loop2`
place nothing (`aggPure`) and are complete at the free reader (`AggLoops`).

`aggregate_claims_completeAtTBR`: complete within `aggB`, by a node of honest shape (`aggHonest`:
its valuation holds the children's count, the hinted value and the grind's windows, `AggQ`) that
pops the batching's hints and is exact at every node, from `completeAt_walkDTBR` on the valuation the
pinned body gives (`aggW_complete`, `aggW_val`), which also points at the batching's hints
(`AggQR`); the path's buffers, calls and loads are the body's (`aggP_*`, by `decide`).

`aggHonest_exact`: a valid tree of honest shape is exact. The body's computed hints are pinned by
the next atom but the grind's two `windows` hints (`aggSites`), exact at a valuation holding the
windows of the proof of work's word (`AggWins`, in `AggQ`); the callees pass `exactFree`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (BytecodeClaim)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Node
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR KidsDTB kidsBoundL Returns Kid OutsOk CallsMatch WalkAt
  completeAt_walkDTBR completeAt_of_rel_pureBatF retEvs bufL bufL_region)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The buffers -/

/-- **The words an honest run leaves in `aggregate_claims`' buffers**, the absorbing rows' tokens
`tk`. -/
def aggConts (m : ℕ) (cf cc : E) (cs : List ChildClaims) (h : BatchingHints) (tk : ℕ → E) : List (List E) :=
  [h.lambdaGrindNonce :: h.sumcheckMessages.flatMap (fun g => [g.1, g.2]),
    (List.range m).map (fun c => cf * gen ^ (24 * c)),
    (List.range m).map (fun c => cc * gen ^ (24 * c)),
    (List.range (m + 1)).flatMap (absRow m (cwOf cs) tk),
    (List.range (m + 1)).flatMap (fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c]),
    (aggRun cs h).1.1,
    (aggRun cs h).1.1.map (1 + ·),
    (List.range (m + 1)).map (bcWeightAt cs h)]

theorem aggConts_fit {m : ℕ} {cf cc : E} {cs : List ChildClaims} {h : BatchingHints} {tk : ℕ → E}
    (hrl : h.sumcheckMessages.length = 23) :
    List.Forall₂ (fun c s => c.length ≤ s) (aggConts m cf cc cs h tk) (aggSizes m) := by
  have hr : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  simp only [aggConts, aggSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, by simp, by simp, ?_, ?_, by rw [hr], by rw [List.length_map, hr], by simp⟩
  · simp; omega
  · simp [List.length_flatMap, absRow_length]; omega
  · simp [List.length_flatMap]; omega

private theorem reads_of_memL' {rd : Reader} {L : Layout} (h : MemL rd L) {b : ℕ} {xs : List E}
    (hq : (b, xs) ∈ L) : ReadsAt rd (gen ^ b) xs := by
  rw [gen_pow_eq_ofK]; exact h (b, xs) hq

private theorem limb0_gen_pow_mul' (b k : ℕ) :
    (gen ^ b).limb 0 * addressOfIndex k = addressOfIndex (b + k) := by
  rw [gen_pow_eq_ofK, Main.addr_ofK]

theorem readsAt_rows' {rd : Reader} {p : E} {n w : ℕ} {f : ℕ → List E}
    (hw : ∀ c, (f c).length = w) (h : ReadsAt rd p ((List.range n).flatMap f)) :
    ∀ c < n, ReadsAt rd (p * gen ^ (w * c)) (f c) := by
  intro c hc
  have := Main.readsAt_flatMap_of (List.range n) (fun c _ => hw c) h c (by simpa using hc)
  simpa using this

theorem loadAt_map' {rd : Reader} {p : E} {n : ℕ} {f : ℕ → E}
    (h : ReadsAt rd p ((List.range n).map f)) : ∀ c < n, LoadHolds rd (p * gen ^ c) 0 (f c) := by
  intro c hc
  have := h c (by simpa using hc)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [loadHolds_mul_gen_pow, Nat.add_zero]
  exact this

/-- **`AggMem` off a memory holding `aggregate_claims`' buffers, the claim at `dst` and the
children's words.** -/
theorem aggMem_of_memL {rd : Reader} {m b0 : ℕ} {cpi cf cc dst : E} {cs : List ChildClaims} {h : BatchingHints}
    {tk : ℕ → E} (hm : MemL rd (bufL b0 (aggSizes m) (aggConts m cf cc cs h tk)))
    (hdst : ReadsAt rd dst (aggOut cs h).toWords) (hkid : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cf cc c cs[c]) :
    AggMem rd m b0 cpi cf cc dst cs h tk := by
  have M : ∀ {b : ℕ} {xs : List E}, (b, xs) ∈ bufL b0 (aggSizes m) (aggConts m cf cc cs h tk) →
      ReadsAt rd (gen ^ b) xs := fun hq => reads_of_memL' hm hq
  have e : bufL b0 (aggSizes m) (aggConts m cf cc cs h tk) =
      [(b0, h.lambdaGrindNonce :: h.sumcheckMessages.flatMap (fun g => [g.1, g.2])),
        (axLf b0, (List.range m).map (fun c => cf * gen ^ (24 * c))),
        (axLc m b0, (List.range m).map (fun c => cc * gen ^ (24 * c))),
        (axAbs m b0, (List.range (m + 1)).flatMap (absRow m (cwOf cs) tk)),
        (axCh m b0, (List.range (m + 1)).flatMap (fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c])),
        (axPt m b0, (aggRun cs h).1.1), (axPt1 m b0, (aggRun cs h).1.1.map (1 + ·)),
        (axW m b0, (List.range (m + 1)).map (bcWeightAt cs h))] := rfl
  rw [e] at M
  have m0 := @List.mem_cons_self
  have mc := @List.mem_cons_of_mem
  exact ⟨M (m0 ..), fun c hc => loadAt_map' (M (mc _ (m0 ..))) c hc,
    fun c hc => loadAt_map' (M (mc _ (mc _ (m0 ..)))) c hc,
    fun c hc => readsAt_rows' (absRow_length m (cwOf cs) tk) (M (mc _ (mc _ (mc _ (m0 ..))))) c (by omega),
    fun c hc => readsAt_rows' (f := fun c => [lamA cs h ^ (2 * c), bcClaimAt cs h c]) (fun _ => rfl)
      (M (mc _ (mc _ (mc _ (mc _ (m0 ..)))))) c (by omega),
    M (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..)))))), M (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))),
    fun c hc => loadAt_map' (M (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (mc _ (m0 ..))))))))) c (by omega),
    hdst, hkid⟩

/-! ## The callees -/

/-- `aggregate_claims`' callees, which place nothing. -/
def aggPureSet : List FnId := [fn_idx% «aggregate_claims_loop0», fn_idx% «aggregate_claims_loop1»,
    fn_idx% «aggregate_claims_loop2», fn_idx% «batch_sumcheck__L23»]

/-- Every member's body places nothing and calls members only. -/
noncomputable def aggPureOk : Bool :=
  aggPureSet.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList aggPureSet fn.body
    | none => true

theorem aggPure_ok : aggPureOk = true := by decide +kernel

theorem aggPure : coreProgram.PureIn aggPureSet := by
  intro g hg fn hf
  have h := List.all_eq_true.mp aggPure_ok g hg
  rw [hf] at h
  exact h

/-! ## The path -/

/-- `aggregate_claims`' body but its `ret`. -/
noncomputable def aggP : List Stmt := (fn% «aggregate_claims»).body.dropLast

theorem agg_last : (fn% «aggregate_claims»).body.getLast? = some (.ret []) := by kernel_rfl

theorem agg_shape : (fn% «aggregate_claims»).body = aggP ++ [.ret []] := by
  have h := agg_last
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [aggP, hl, List.dropLast_concat]

theorem aggP_straight : aggP.all Stmt.straight = true := by decide +kernel

theorem aggP_allocs : aggP.filterMap Stmt.allocSz = [(pv 0, .inl 47), (pv 2, .inr (prm 0)), (pv 3, .inr (prm 0)),
    (pv 5, .inr (pv 4)), (pv 26, .inr (pv 25)), (pv 31, .inl 23), (pv 35, .inl 23), (pv 37, .inr (pv 36))] := by
  decide +kernel

theorem aggP_addrs : aggP.filterMap Stmt.addrS = [] := by decide +kernel

theorem aggP_calls : aggP.filterMap Stmt.callS =
    [(some (pv 6), fn_idx% «aggregate_claims_loop0», [pv 7, prm 0, pv 5, prm 2, pv 2, prm 3, pv 3, prm 1], []),
      (some (pv 27), fn_idx% «aggregate_claims_loop1», [pv 28, prm 0, pv 26, pv 2, pv 3, pv 24, pv 9], []),
      (none, fn_idx% «batch_sumcheck__L23», [pv 11, pv 32, pv 30, pv 31, prm 5], [pv 33, pv 34]),
      (some (pv 38), fn_idx% «aggregate_claims_loop2», [pv 39, prm 0, pv 2, pv 3, pv 35, pv 26, pv 37, pv 9], [])] := by
  decide +kernel

/-- The loads `aggregate_claims` may make: the first and last absorbing rows, the nonce, the
grind's table reads, the first and last records, the point and the point plus one, the first and
last weights, the claim at `defer_stmt`. -/
noncomputable def aggLoadPtrs : List (V × ℕ × ℕ) :=
  [(pv 5, 0, 9), (pv 8, 0, 9), (pv 0, 0, 1), (pv 18, 0, 1), (pv 19, 0, 1), (pv 20, 0, 1), (pv 21, 0, 1),
    (pv 22, 0, 1), (pv 23, 0, 1), (pv 26, 0, 2), (pv 29, 1, 2), (pv 31, 0, 23), (pv 35, 0, 23), (pv 37, 0, 1),
    (pv 40, 0, 1), (prm 4, 0, 24)]

/-- A load's pointer and offset are among `aggLoadPtrs`' (pointer, first offset, bound). -/
noncomputable def aggLoadOk (q : V × ℕ) : Bool :=
  aggLoadPtrs.any fun e => q.1 == e.1 && decide (e.2.1 ≤ q.2) && decide (q.2 < e.2.2)

theorem aggP_loads : (aggP.filterMap Stmt.loadS).all aggLoadOk = true := by decide +kernel

theorem agg_loop : coreProgram.loop fn_idx% «aggregate_claims» = false := by
  rw [Program.loop_of_find? find_aggregate_claims]; decide +kernel

/-! ## The node -/

/-- `aggregate_claims`' callees' bounds, in call order. -/
def aggBs (fs SB SK : FnId → ℕ) (m : ℕ) : List ℕ :=
  [m * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs fn_idx% «aggregate_claims_loop0»,
    m * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1»,
    SB fn_idx% «batch_sumcheck__L23»,
    m * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2»]

/-- `aggregate_claims`' callees' words. -/
def aggKB (fs SB SK : FnId → ℕ) (m : ℕ) : ℕ :=
  (m * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs fn_idx% «aggregate_claims_loop0») +
    ((m * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs fn_idx% «aggregate_claims_loop1») +
    (SB fn_idx% «batch_sumcheck__L23» +
    ((m * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs fn_idx% «aggregate_claims_loop2») + 0)))

/-- **`aggregate_claims`' words bound** on `m` children: its frame, its `HeapBuf`s, its callees'. -/
def aggB (fs : FnId → ℕ) (SB SK : FnId → ℕ) (m : ℕ) : ℕ :=
  fs fn_idx% «aggregate_claims» + (aggSizes m).sum + aggKB fs SB SK m

/-- The grind's windows at the proof of work's word `pv 10`: the five `11`-bit windows from bit `2`,
the top window's `7` bits. -/
def AggWins (σ : Val) : Prop :=
  (∀ i < 5, σ (pv (12 + i)) = gen ^ (gcV 2 (σ (pv 10)) (5 - i) % 2 ^ 11)) ∧ σ (pv 17) = gen ^ gcV 2 (σ (pv 10)) 0

/-! ## The batching's sponge at the last row -/

/-- A block of four scalars absorbed into a sponge with four waiting permutes it, the block waiting. -/
theorem absorb_block {s : Fs} (hs : s.pend.length = 4) (a b c d : E) (t : ℕ) :
    s.absorbAll [a, b, c, d] t = ⟨s.perm, [a, b, c, d].map (·, t)⟩ := by
  have h1 : s.absorb a t = ⟨s.perm, [(a, t)]⟩ := by simp [Fs.absorb, hs, rateScalars]
  rw [Fs.absorbAll_cons, h1, absorbAll_short _ _ t (by simp)]
  rfl

/-- **Whole blocks absorbed** into a sponge with four waiting: the last block waits. -/
theorem absorb_blocks (t : ℕ) : ∀ (k : ℕ) {s : Fs} {xs : List E}, s.pend.length = 4 →
    xs.length = 4 * (k + 1) → (s.absorbAll xs t).pend = (xs.drop (4 * k)).map (·, t)
  | k, s, xs, hs, hl => by
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    all_goals try (simp at hl; done)
    all_goals try (simp at hl; omega)
    rw [show s.absorbAll (a :: b :: c :: d :: rest) t = (s.absorbAll [a, b, c, d] t).absorbAll rest t from rfl,
      absorb_block hs]
    cases k with
    | zero =>
      obtain rfl : rest = [] := by simpa using hl
      rfl
    | succ k =>
      rw [absorb_blocks t k (by simp) (by simp at hl; omega)]
      simp only [show 4 * (k + 1) = 4 * k + 4 by ring, List.drop_succ_cons]

/-- **The batching's sponge waits on the last child's last two carried words and two zeros**, its rate the last
absorbing row's. -/
theorem aggAbs_rate {cs : List ChildClaims} {m : ℕ} (hm : 0 < m) (hcl : cs.length = m)
    (hlen : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = 23 ∧ c.carriedClaim.bytecodePoint.length = 23) :
    (aggAbs cs).pend.length = 4 ∧ rateOf (aggAbs cs).pend = absRate m (cwOf cs) m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hcells : cs.flatMap Batch.childCells = cs.flatMap fun c => c.toWords ++ [0, 0] :=
    List.flatMap_congr fun c hc => childCells_eq c (hlen c hc).1 (hlen c hc).2
  have hw : ∀ c ∈ cs, (c.toWords ++ [(0 : E), 0]).length = 52 := fun c hc => by
    simp [ChildClaims.toWords, digestCells, BytecodeClaim.toWords, (hlen c hc).1, (hlen c hc).2]
  have hL : (cs.flatMap fun c => c.toWords ++ [(0 : E), 0]).length = 4 * (13 * (k + 1) - 1 + 1) := by
    rw [List.length_flatMap, List.map_congr_left hw]
    simp [hcl]; omega
  have hp : (aggAbs cs).pend = ((cs.flatMap fun c => c.toWords ++ [(0 : E), 0]).drop
      (4 * (13 * (k + 1) - 1))).map (·, dsObserve) := by
    rw [aggAbs, Batch.cellsBeforeChallenge, Fs.absorbAll, List.foldl_append, ← Fs.absorbAll, ← Fs.absorbAll,
      hcl, absorb_head, hcells]
    exact absorb_blocks _ _ rfl hL
  obtain ⟨cs', c, rfl⟩ : ∃ cs' c, cs = cs' ++ [c] := ⟨cs.dropLast, cs.getLast (by
    intro h; simp [h] at hcl), (List.dropLast_append_getLast _).symm⟩
  have hk : cs'.length = k := by simpa using hcl
  have hc := hlen c (by simp)
  have hl' : (cs'.flatMap fun c => c.toWords ++ [(0 : E), 0]).length = 52 * k := by
    rw [List.length_flatMap, List.map_congr_left fun c' hc' => hw c' (by simp [hc'])]
    simp [hk, mul_comm]
  have hC : c.carriedClaim.toWords.length = 24 := by simp [BytecodeClaim.toWords, hc.2]
  have hAB : (digestCells c.publicInput ++ c.freshClaim.toWords).length = 26 := by
    simp [digestCells, BytecodeClaim.toWords, hc.1]
  have hd : ((cs' ++ [c]).flatMap fun c => c.toWords ++ [(0 : E), 0]).drop (4 * (13 * (k + 1) - 1)) =
      [c.carriedClaim.toWords.getD 22 0, c.carriedClaim.toWords.getD 23 0, 0, 0] := by
    rw [List.flatMap_append, List.drop_append, List.drop_eq_nil_of_le (by rw [hl']; omega),
      List.nil_append, hl', show 4 * (13 * (k + 1) - 1) - 52 * k = 48 by omega]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ChildClaims.toWords, List.append_assoc]
    rw [← List.append_assoc (digestCells _), List.drop_append, List.drop_eq_nil_of_le (by rw [hAB]; omega),
      List.nil_append, hAB, show 48 - 26 = 22 from rfl, List.drop_append_of_le_length (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  rw [hp, hd]
  refine ⟨rfl, ?_⟩
  rw [rateOf_four _ _ rfl]
  simp [absRate, cwOf, hk, dsObserve]

/-- **The words of `aggregate_claims`' last row's and nonce's permutations** (pinned): the rate cells, challenge
and second cell of the batching's sponge `aggAbs cs`, the challenge and proof of work's cell of the nonce's. -/
def AggK (cs : List ChildClaims) (σ : Val) : Prop :=
  [σ (pv 42), σ (pv 43), σ (pv 44), σ (pv 45), σ (pv 46), σ (pv 47), σ (pv 48), σ (pv 49)] =
      rateOf (aggAbs cs).pend ∧
    σ (pv 50) = challengeOf (aggAbs cs).perm ∧ σ (pv 51) = powCell (aggAbs cs).perm ∧
    σ (pv 9) = challengeOf (aggN cs (σ (pv 41))) ∧ σ (pv 10) = powCell (aggN cs (σ (pv 41)))

/-- What the honest node's valuation holds: the children's count, the hinted value, the grind's
windows, its permutations' words (`AggK`). -/
def AggQ (m : ℕ) (cs : List ChildClaims) (h : BatchingHints) (σ : Val) : Prop :=
  σ (prm 0) = gen ^ m ∧ σ (pv 1) = h.finalBytecodeValue ∧ AggWins σ ∧ AggK cs σ

/-- `AggQ`, and a pointer at the batching's hints on the memory `rd`. -/
def AggQR (m : ℕ) (cs : List ChildClaims) (h : BatchingHints) (rd : Reader) (σ : Val) : Prop :=
  AggQ m cs h σ ∧ ReadsAt rd (σ (pv 0)) (h.lambdaGrindNonce :: h.sumcheckMessages.flatMap fun g => [g.1, g.2])

/-- No predicate on `aggregate_claims`' callees' trees. -/
def aggTs : List (Tree → Prop) := [fun _ => True, fun _ => True, fun _ => True, fun _ => True]

/-- **`aggregate_claims`' honest shape** on `m` children. -/
def aggHonest (m : ℕ) (cs : List ChildClaims) (h : BatchingHints) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQ m cs h)
    (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) aggTs

/-- A node of honest shape under a weaker predicate on its valuation. -/
theorem nodeHonest_mono {P : Core.Program} {f : FnId} {Q Q' : Val → Prop} {cs : Val → List Call}
    {bs : Val → List ℕ} {Ts : List (Tree → Prop)} {t : Tree} (h : NodeHonest P f Q cs bs Ts t)
    (hq : ∀ σ, Q σ → Q' σ) : NodeHonest P f Q' cs bs Ts t := by
  obtain ⟨σ, ks, e, hQ, hc, hl, hT⟩ := h
  exact ⟨σ, ks, e, hq σ hQ, hc, hl, hT⟩

/-- The honest shape on the memory `rd`, pointing at the batching's hints (`AggQR`). -/
def aggHonestR (m : ℕ) (cs : List ChildClaims) (h : BatchingHints) (rd : Reader) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQR m cs h rd)
    (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) aggTs

/-! ## Exactness -/

/-- The grind's two `windows` hints, of the proof of work's word. -/
noncomputable def aggSites : List Atom :=
  [.hint (.windowsExp (pv 10) 2 11 5 (.stack [pv 12, pv 13, pv 14, pv 15, pv 16])),
    .hint (.windowsExp (pv 10) 57 7 1 (.stack [pv 17]))]

/-- `aggregate_claims`' computed hints are pinned by the next atom, but `aggSites`. -/
theorem agg_pinned : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ aggSites)) pinsInverse
    (fn% «aggregate_claims»).body = true := by
  decide +kernel

/-- **The grind's windows are exact** at a valuation holding them (`AggWins`). -/
theorem aggSites_exact {rd : Reader} {σ : Val} (hw : AggWins σ) : ∀ a ∈ aggSites, a.Exact rd σ := by
  have hsum : 2 + 11 * gcW 2 + gcTop 2 = 64 := by rw [gcW_two, gcTop_two]
  intro a ha
  simp only [aggSites, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have e : ∀ i < 5, σ (pv (12 + i)) = ofK (Parameters.addressOfIndex
        ((LeanVM.Prover.Exec.wordNat (σ (pv 10)) >>> (2 + i * 11)) % 2 ^ 11)) := fun i hi => by
      rw [hw.1 i hi, wordNat_window _ (by omega), gen_pow_eq_ofK, gcV, gcW_two,
        show 5 - (5 - i) = i by omega, Nat.mul_comm 11 i]
    show [σ (pv 12), σ (pv 13), σ (pv 14), σ (pv 15), σ (pv 16)] = _
    rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega)]
    rfl
  · show [σ (pv 17)] = [ofK (Parameters.addressOfIndex
      ((LeanVM.Prover.Exec.wordNat (σ (pv 10)) >>> (57 + 0 * 7)) % 2 ^ 7))]
    have hlt := gcV_zero_lt hsum (σ (pv 10))
    rw [gcTop_two] at hlt
    rw [hw.2, gen_pow_eq_ofK, wordNat_window _ (by omega), ← Nat.mod_eq_of_lt hlt]
    rfl

/-- `aggregate_claims`' callees pass `exactFree`. -/
theorem agg_callees_free : ∀ g ∈ Stmt.blockCallees (fn% «aggregate_claims»).body, ExactFreeG g := by
  have hall : (Stmt.blockCallees (fn% «aggregate_claims»).body).all
      (fun g => exactCallee idx% «aggregate_claims» g) = true := by
    decide +kernel
  exact fun g hg => exactFreeG_of_callee (List.all_eq_true.mp hall g hg)

/-- **A valid tree of `aggregate_claims`' honest shape is exact**, every node. -/
theorem aggHonest_exact {m : ℕ} {cs : List ChildClaims} {h : BatchingHints} {rd : Reader} {t : Tree}
    {args rets : List E} (ht : aggHonest m cs h t) (hv : t.Valid coreProgram rd args rets) :
    t.Every (ExactAt coreProgram rd) := by
  obtain ⟨σ, ks, rfl, hQ, -⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, hk⟩ := hv
  rw [find_aggregate_claims, Option.some.injEq] at hf
  subst hf
  rw [Tree.every_node]
  refine ⟨exactAt_of_walk find_aggregate_claims hw (exact_of_sites agg_pinned hw hes fun a ha _ =>
    aggSites_exact hQ.2.2.1 a ha), ?_⟩
  refine Tree.EveryKids.mono (fun f σ h => h rd)
    (everyKids_of_everyIn (coreProgram_exactIn rd) ks σ (calls es) hk fun c hc => ?_)
  exact agg_callees_free c.f (walk_callees (σ := σ) _ (by rw [hw]; exact hc))

/-- The callees at the buffers from `b0`, reading the words `Lk`. -/
def aggKids (m b0 : ℕ) (cpi cf cc tabs : E) (cs : List ChildClaims) (h : BatchingHints) (Lk : Layout) :
    List Kid :=
  [⟨fn_idx% «aggregate_claims_loop0», true,
      [1, gen ^ m, gen ^ axAbs m b0, cf, gen ^ axLf b0, cc, gen ^ axLc m b0, cpi], Lk, Returns []⟩,
    ⟨fn_idx% «aggregate_claims_loop1», true,
      [1, gen ^ m, gen ^ axCh m b0, gen ^ axLf b0, gen ^ axLc m b0, lamA cs h * lamA cs h, lamA cs h], Lk,
      Returns []⟩,
    ⟨fn_idx% «batch_sumcheck__L23», true, [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs], Lk,
      Returns [0, (aggRun cs h).1.2]⟩,
    ⟨fn_idx% «aggregate_claims_loop2», true,
      [1, gen ^ m, gen ^ axLf b0, gen ^ axLc m b0, gen ^ axPt1 m b0, gen ^ axCh m b0, gen ^ axW m b0, lamA cs h],
      Lk, Returns []⟩]

theorem pin_val {σ : Val} {p : AggPins} (h : aggPinVs.map σ = p.vals) (i : ℕ) (hi : i < 52) :
    σ (pv i) = p.vals.getD i 0 := by
  have hl : i < aggPinVs.length := by simpa [aggPinVs] using hi
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, pv, List.getD_eq_getElem _ _ hl]

theorem prm_val {σ : Val} {args : List E} (h : (fn% «aggregate_claims»).params.map σ = args) (i : ℕ)
    (hi : i < (fn% «aggregate_claims»).params.length) : σ (prm i) = args.getD i 0 := by
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, prm, List.getD_eq_getElem _ _ hi]

theorem agg_params_length : (fn% «aggregate_claims»).params.length = 6 := by decide +kernel

private theorem regionL_of_mem' {L : Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {k : ℕ}
    (hk : k < xs.length) : RegionL L (b + k) := ⟨(b, xs), hq, by simp, by simp; omega⟩

/-- `aggregate_claims`' callees' predicates, `T0` its absorbing loop's, `T2` its sumcheck's. -/
def aggTsW (T0 T2 : Tree → Prop) : List (Tree → Prop) := [T0, fun _ => True, T2, fun _ => True]

private theorem kidsT_mono' : ∀ {cs : List Call} {Ts Ts' : List (Tree → Prop)} {ks : List Tree},
    List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts ks → KidsT cs Ts' ks
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons h hs, ⟨h1, h2⟩ => ⟨fun ht => h _ (h1 ht), kidsT_mono' hs h2⟩
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], [], _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, [], _, _ => trivial

private theorem nodeHonest_monoTs {f : FnId} {Q Q' : Val → Prop} {cs : Val → List Call} {bs : Val → List ℕ}
    {Ts Ts' : List (Tree → Prop)} {t : Tree} (h : NodeHonest coreProgram f Q cs bs Ts t)
    (hT : List.Forall₂ (fun T T' => ∀ t, T t → T' t) Ts Ts') (hq : ∀ σ, Q σ → Q' σ) :
    NodeHonest coreProgram f Q' cs bs Ts' t := by
  obtain ⟨σ, ks, e, hQ, hc, hl, hk⟩ := h
  exact ⟨σ, ks, e, hq σ hQ, hc, hT.length_eq ▸ hl, kidsT_mono' hT hk⟩

/-- A node of honest shape whose absorbing loop and sumcheck satisfy predicates is one of `aggregate_claims`' honest
shape. -/
theorem aggHonest_of_W {m : ℕ} {cs : List ChildClaims} {h : BatchingHints} {Q : Val → Prop} {T0 T2 : Tree → Prop}
    {t : Tree} (ht : NodeHonest coreProgram fn_idx% «aggregate_claims» Q
      (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) (aggTsW T0 T2) t)
    (hq : ∀ σ, Q σ → AggQ m cs h σ) : aggHonest m cs h t :=
  nodeHonest_monoTs ht (.cons (fun _ _ => trivial) (.cons (fun _ h => h) (.cons (fun _ _ => trivial)
    (.cons (fun _ h => h) .nil)))) hq

/-- **`aggregate_claims` is complete, placed, by a tree of honest shape popping the batching's hints,
every node exact, within `aggB`**, its absorbing loop's tree satisfying `T0`, its sumcheck's `T2`: on `1 ≤ m ≤ 16`
children whose words the caller's words `Lin` hold, the window tables at `tabs`, the hints of an
accepting batching, writing the batching's claim, which `Lin` holds at `g^ds`; the absorbing rows'
tokens any `tk`; the loop and the sumcheck complete by trees of `T0`, `T2` on any words holding the node's buffers. -/
theorem aggregate_claims_completeAtTBRW (fs : FnId → ℕ) (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    {out : BytecodeClaim} (hrl : h.sumcheckMessages.length = 23) (hb : Batch.batchCore cs h = some out)
    {cpi cfresh ccarried tabs : E} {ds : ℕ} {Lin : Layout} (tk : ℕ → E)
    (hcw : ∀ rd, MemL rd Lin → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (htabs : ∀ rd, LowDef 16 rd → MemL rd Lin → WinTabs rd tabs)
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ RegionL Lin i)
    (hdst : (ds, out.toWords) ∈ Lin) (T0 : Tree → Prop)
    (h0 : ∀ (b0 : ℕ) (Lk : Layout), (∀ rd, MemL rd Lk → AggMem rd m b0 cpi cfresh ccarried (gen ^ ds) cs h tk) →
      CompleteAtDTB fs cert 16 fn_idx% «aggregate_claims_loop0» Lk
        [1, gen ^ m, gen ^ axAbs m b0, cfresh, gen ^ axLf b0, ccarried, gen ^ axLc m b0, cpi] (Returns []) T0
        (m * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs fn_idx% «aggregate_claims_loop0»))
    (T2 : Tree → Prop)
    (h2 : ∀ (b0 : ℕ) (Lk : Layout), (∀ rd, MemL rd Lk → AggMem rd m b0 cpi cfresh ccarried (gen ^ ds) cs h tk) →
      CompleteAtDTB fs cert 16 fn_idx% «batch_sumcheck__L23» Lk [0, gen ^ b0 * gen, bcClaimAt cs h m, gen ^ axPt m b0, tabs]
        (Returns [0, (aggRun cs h).1.2]) T2 (SB fn_idx% «batch_sumcheck__L23»)) :
    CompleteAtDTBR fs cert 16 fn_idx% «aggregate_claims» Lin [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs]
      (Returns []) (fun rd t => ((aggHonest m cs h t ∧ t.pops coreProgram rd = Hints.batchPushes h) ∧
        t.Every (ExactAt coreProgram rd)) ∧ NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQ m cs h)
          (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) (aggTsW T0 T2) t)
      (aggB fs SB SK m) := by
  obtain ⟨hout, -, -⟩ := batch_out hb
  subst hout
  have hm' : m < 2 ^ 64 - 1 := by omega
  have hne : (1 : E) + gen ^ m ≠ 0 := by
    rw [Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff hm']; omega
  have hrs : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  have hdl : (aggOut cs h).toWords.length = 24 := by
    simp only [aggOut, BytecodeClaim.toWords, List.length_append, hrs, List.length_singleton]
  set Own : ℕ → Layout := fun fp => bufL (fp + fs fn_idx% «aggregate_claims») (aggSizes m)
    (aggConts m cfresh ccarried cs h tk) with hOwn
  have hM : ∀ fp rd, MemL rd (Own fp ++ Lin) →
      AggMem rd m (fp + fs fn_idx% «aggregate_claims») cpi cfresh ccarried (gen ^ ds) cs h tk := fun fp rd hm => by
    obtain ⟨h1, h2⟩ := Main.memL_append.mp hm
    exact aggMem_of_memL h1 (reads_of_memL' h2 hdst) (hcw rd h2)
  have hL : ∀ {g : FnId} (hT : TotalLeOn coreProgram fs g LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK g + fs g))
      (rest rets : List E) (rd : Reader) (t : Tree), t.name = g →
      t.Valid coreProgram rd ((1 : E) :: gen ^ m :: rest) rets → t.BufsOk coreProgram →
      t.total fs ≤ m * iterK fs SK g + fs g := fun hT rest rets rd t hn hv hb => by
    have := hT rd t _ rets hn (loopPre_gen (by omega) hm' rest) hv hb
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    rwa [logG_gen_pow hm'] at this
  refine CompleteAtDTBR.monoV (T := fun rd => NodeHonest coreProgram fn_idx% «aggregate_claims» (AggQR m cs h rd)
    (fun σ ↦ calls (retEvs (fn% «aggregate_claims») σ)) (fun _ ↦ aggSizes m) (aggTsW T0 T2)) ?_ le_rfl
    fun rd t _ hv ht => ?_
  swap
  · have ht' : aggHonest m cs h t := aggHonest_of_W ht fun _ hq => hq.1
    refine ⟨⟨⟨ht', ?_⟩, aggHonest_exact ht' hv⟩, nodeHonest_mono ht fun _ hq => hq.1⟩
    obtain ⟨σ, ks, rfl, ⟨hQ, hR⟩, -⟩ := ht
    exact aggregate_claims_pops hrl hQ.2.1 hR _ _ _ _ hv
  refine completeAt_walkDTBR find_aggregate_claims agg_loop 16 Lin _ [] (aggSizes m)
    (fun _ => aggConts m cfresh ccarried cs h tk) (fun _ => aggConts_fit hrl)
    (fun fp => aggKids m (fp + fs fn_idx% «aggregate_claims») cpi cfresh ccarried tabs cs h (Own fp ++ Lin))
    (AggQR m cs h) (aggTsW T0 T2) (aggBs fs SB SK m) (aggKB fs SB SK m) (fun fp => ?_) (fun fp => ?_) (fun fp => by
      simp [aggKids, aggTsW]) (fun fp k hk _ i hi => ?_) (fun fp rd h1 h2 k hk => ?_) ?_
  · -- the callees
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, trivial⟩
    · exact h0 _ _ (hM fp)
    · exact (completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
        (fun rd _ hm => agg_l26 (by omega) hcl (hM fp rd hm)) 16 (hL h26 _ _)).toDTB
    · exact h2 _ _ (hM fp)
    · exact (completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
        (fun rd _ hm => agg_l27 (by omega) hcl hrl (hM fp rd hm)) 16 (hL h27 _ _)).toDTB
  · simp [aggKids, kidsBoundL, aggBs, aggKB]
  · simp only [aggKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hkL : k.Lin = Own fp ++ Lin := by rcases hk with rfl | rfl | rfl | rfl <;> rfl
    rw [hkL] at hi
    obtain ⟨q, hq, hq1, hq2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inr ⟨q, hq, hq1, hq2⟩
    · exact Or.inl ⟨q, hq, hq1, hq2⟩
  · simp only [aggKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact Main.memL_append.mpr ⟨h1, h2⟩
  -- the node
  intro fp outs ho rd hlow hB hLin
  set b0 := fp + fs fn_idx% «aggregate_claims» with hb0
  have hmem := hM fp rd (Main.memL_append.mpr ⟨hB, hLin⟩)
  have hW := aggW_complete hlow.free_eq (by omega) hcl hrl hb hmem (gcRc_of_lowDef (by norm_num) hlow)
    (htabs rd hlow hLin)
  obtain ⟨σ, hp, hpins, hh⟩ := aggW_val ((aggW_iff rd _ _ _ _ _ _ _ _).mpr hW)
  have P := pin_val hpins
  have A := prm_val hp
  have hK : AggK cs σ := by
    obtain ⟨-, hrate⟩ := aggAbs_rate (by omega) hcl fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact ⟨(hcw rd hLin j hj).1, (hcw rd hLin j hj).2.1⟩
    refine ⟨?_, by rw [P 50 (by omega)]; rfl, by rw [P 51 (by omega)]; rfl,
      by rw [P 9 (by omega), P 41 (by omega)]; rfl, by rw [P 10 (by omega), P 41 (by omega)]; rfl⟩
    rw [P 42 (by omega), P 43 (by omega), P 44 (by omega), P 45 (by omega), P 46 (by omega), P 47 (by omega),
      P 48 (by omega), P 49 (by omega), hrate]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  refine ⟨σ, _, hp, hh, fun es vs hw => ?_, ⟨A 0 (by rw [agg_params_length]; omega), P 1 (by omega),
    ⟨fun i hi => ?_, by rw [P 17 (by omega), P 10 (by omega)]; rfl⟩, hK⟩,
    by rw [P 0 (by omega)]; exact hmem.msgs⟩
  swap
  · rw [P (12 + i) (by omega), P 10 (by omega)]
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals rfl
  rw [agg_shape, walk_straight σ [] aggP aggP_straight] at hw
  obtain ⟨rfl, -⟩ : aggP.flatMap (slEvs σ) = es ∧ [] = vs := by injection hw with e1 e2; exact ⟨e1, e2⟩
  obtain ⟨hpd, hpa, hpad, hpc⟩ := straight_parts σ _ aggP_straight
  set p := aggPinsAt m b0 cs h tabs with hpdef
  have v : ∀ i (hi : i < 52), σ (pv i) = p.vals.getD i 0 := P
  have a : ∀ i (hi : i < 6), σ (prm i) = [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs].getD i 0 :=
    fun i hi => A i (by rw [agg_params_length]; exact hi)
  have hz : ∀ {sz x j : ℕ}, (sz, x) ∈ (aggSizes m).zip (bases b0 (aggSizes m)) → x ≤ j → j < x + sz →
      ownData cert fp b0 fn_idx% «aggregate_claims» (aggSizes m) (aggP.flatMap (slEvs σ)) j :=
    fun hq h1 h2 => Or.inl ⟨_, hq, h1, h2⟩
  have zl : (aggSizes m).zip (bases b0 (aggSizes m)) = [(47, b0), (m, axLf b0), (m, axLc m b0),
      (9 * (m + 1), axAbs m b0), (2 * (m + 1), axCh m b0), (23, axPt m b0), (23, axPt1 m b0), (m + 1, axW m b0)] :=
    rfl
  have hloc : ∀ (b k : ℕ), (gen ^ b).limb 0 * addressOfIndex k = addressOfIndex (b + k) := limb0_gen_pow_mul'
  obtain ⟨o1, o2, o3, o4, rfl⟩ : ∃ o1 o2 o3 o4, outs = [o1, o2, o3, o4] := by
    match outs, ho with
    | [o1, o2, o3, o4], _ => exact ⟨o1, o2, o3, o4, rfl⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := ho
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpa, aggP_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id]
    rw [a 0 (by omega), v 4 (by omega), v 25 (by omega), v 36 (by omega)]
    show [47, logG (gen ^ m), logG (gen ^ m), logG (gen ^ (9 * (m + 1))), logG (gen ^ (2 * (m + 1))), 23, 23,
      logG (gen ^ (m + 1))] = aggSizes m
    rw [logG_gen_pow hm', logG_gen_pow (by omega), logG_gen_pow (by omega), logG_gen_pow (by omega)]
    rfl
  · rw [hpd, aggP_allocs]
    simp only [List.map_cons, List.map_nil]
    rw [v 0 (by omega), v 2 (by omega), v 3 (by omega), v 5 (by omega), v 26 (by omega), v 31 (by omega),
      v 35 (by omega), v 37 (by omega)]
    simp only [aggSizes, bases, List.map_cons, List.map_nil, ← gen_pow_eq_ofK]
    rfl
  · intro q hq
    rw [hpad, aggP_addrs] at hq
    simp at hq
  · rw [hpc, aggP_calls]
    simp only [List.map_cons, List.map_nil, mkCall]
    rw [v 6 (by omega), v 27 (by omega), v 38 (by omega)]
    refine ⟨rfl, decide_eq_true hne, fun _ => ⟨?_, by rw [(h1 rfl).1]; rfl⟩,
      rfl, decide_eq_true hne, fun _ => ⟨?_, by rw [(h2 rfl).1]; rfl⟩,
      rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, decide_eq_true hne, fun _ => ⟨?_, by rw [(h4 rfl).1]; rfl⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil]
      rw [v 7 (by omega), a 0 (by omega), v 5 (by omega), a 2 (by omega), v 2 (by omega), a 3 (by omega),
        v 3 (by omega), a 1 (by omega)]
      rfl
    · simp only [List.map_cons, List.map_nil]
      rw [v 28 (by omega), a 0 (by omega), v 26 (by omega), v 2 (by omega), v 3 (by omega), v 24 (by omega),
        v 9 (by omega)]
      rfl
    · simp only [List.map_cons, List.map_nil]
      rw [v 11 (by omega), v 32 (by omega), v 30 (by omega), v 31 (by omega), a 5 (by omega)]
      rfl
    · simp only [List.map_cons, List.map_nil]
      rw [v 33 (by omega), v 34 (by omega), (h3 rfl).1]
      rfl
    · simp only [List.map_cons, List.map_nil]
      rw [v 39 (by omega), a 0 (by omega), v 2 (by omega), v 3 (by omega), v 35 (by omega), v 26 (by omega),
        v 37 (by omega), v 9 (by omega)]
      rfl
  · intro A hA
    rw [loadAddrs_straight σ _ aggP_straight] at hA
    obtain ⟨⟨q, off⟩, hq, rfl⟩ := List.mem_map.mp hA
    have hok := List.all_eq_true.mp aggP_loads _ hq
    simp only [aggLoadOk, aggLoadPtrs, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ |
      ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, ho1⟩, ho⟩ |
      ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩ | ⟨⟨rfl, -⟩, ho⟩
    · rw [v 5 (by omega)]
      exact ⟨_, hloc _ _, Or.inr (hz (sz := 9 * (m + 1)) (x := axAbs m b0) (by rw [zl]; simp) (by omega) (by omega))⟩
    · rw [v 8 (by omega)]
      refine ⟨axAbs m b0 + 9 * m + off, ?_, Or.inr (hz (sz := 9 * (m + 1)) (x := axAbs m b0) (by rw [zl]; simp)
        (by omega) (by omega))⟩
      show (gen ^ axAbs m b0 * gen ^ (9 * m)).limb 0 * addressOfIndex off = _
      rw [← pow_add, hloc]
    · rw [v 0 (by omega)]
      exact ⟨_, hloc _ _, Or.inr (hz (sz := 47) (x := b0) (by rw [zl]; simp) (by omega) (by omega))⟩
    · obtain rfl : off = 0 := by omega
      obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 0) (lt_of_lt_of_le (by have := gcV_zero_lt (b := 2) (by rw [gcW_two, gcTop_two]) (powA cs h); rwa [gcTop_two] at this) (by norm_num))
      rw [v 18 (by omega)]
      exact ⟨i, hi, Or.inl hR⟩
    · obtain rfl : off = 0 := by omega
      obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 1 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
      rw [v 19 (by omega)]
      exact ⟨i, hi, Or.inl hR⟩
    · obtain rfl : off = 0 := by omega
      obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 2 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
      rw [v 20 (by omega)]
      exact ⟨i, hi, Or.inl hR⟩
    · obtain rfl : off = 0 := by omega
      obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 3 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
      rw [v 21 (by omega)]
      exact ⟨i, hi, Or.inl hR⟩
    · obtain rfl : off = 0 := by omega
      obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 4 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
      rw [v 22 (by omega)]
      exact ⟨i, hi, Or.inl hR⟩
    · obtain rfl : off = 0 := by omega
      obtain ⟨i, hi, hR⟩ := htR (gcV 2 (powA cs h) 5 % 2 ^ 11) (Nat.mod_lt _ (by positivity))
      rw [v 23 (by omega)]
      exact ⟨i, hi, Or.inl hR⟩
    · rw [v 26 (by omega)]
      exact ⟨_, hloc _ _, Or.inr (hz (sz := 2 * (m + 1)) (x := axCh m b0) (by rw [zl]; simp) (by omega) (by omega))⟩
    · obtain rfl : off = 1 := by omega
      rw [v 29 (by omega)]
      refine ⟨axCh m b0 + 2 * m + 1, ?_, Or.inr (hz (sz := 2 * (m + 1)) (x := axCh m b0) (by rw [zl]; simp)
        (by omega) (by omega))⟩
      show (gen ^ axCh m b0 * gen ^ (2 * m)).limb 0 * addressOfIndex 1 = _
      rw [← pow_add, hloc]
    · rw [v 31 (by omega)]
      exact ⟨_, hloc _ _, Or.inr (hz (sz := 23) (x := axPt m b0) (by rw [zl]; simp) (by omega) (by omega))⟩
    · rw [v 35 (by omega)]
      exact ⟨_, hloc _ _, Or.inr (hz (sz := 23) (x := axPt1 m b0) (by rw [zl]; simp) (by omega) (by omega))⟩
    · rw [v 37 (by omega)]
      exact ⟨_, hloc _ _, Or.inr (hz (sz := m + 1) (x := axW m b0) (by rw [zl]; simp) (by omega) (by omega))⟩
    · rw [v 40 (by omega)]
      refine ⟨axW m b0 + m + off, ?_, Or.inr (hz (sz := m + 1) (x := axW m b0) (by rw [zl]; simp)
        (by omega) (by omega))⟩
      show (gen ^ axW m b0 * gen ^ m).limb 0 * addressOfIndex off = _
      rw [← pow_add, hloc]
    · rw [a 4 (by omega)]
      exact ⟨_, hloc _ _, Or.inl (regionL_of_mem' hdst (by rw [hdl]; omega))⟩


/-- **`aggregate_claims` is complete, placed, by a tree of honest shape popping the batching's hints,
every node exact, within `aggB`**: on `1 ≤ m ≤ 16` children whose words the caller's words `Lin`
hold, the window tables at `tabs`, the hints of an accepting batching, writing the batching's claim,
which `Lin` holds at `g^ds`; the absorbing rows' tokens any `tk`. -/
theorem aggregate_claims_completeAtTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
    (h25 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
          fn_idx% «aggregate_claims_loop0»))
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : TotalLe coreProgram fs fn_idx% «batch_sumcheck__L23» (fun _ => SB fn_idx% «batch_sumcheck__L23»))
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    {out : BytecodeClaim} (hrl : h.sumcheckMessages.length = 23) (hb : Batch.batchCore cs h = some out)
    {cpi cfresh ccarried tabs : E} {ds : ℕ} {Lin : Layout} (tk : ℕ → E)
    (hcw : ∀ rd, MemL rd Lin → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (htabs : ∀ rd, LowDef 16 rd → MemL rd Lin → WinTabs rd tabs)
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ RegionL Lin i)
    (hdst : (ds, out.toWords) ∈ Lin) :
    CompleteAtDTBR fs cert 16 fn_idx% «aggregate_claims» Lin [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs]
      (Returns []) (fun rd t => (aggHonest m cs h t ∧ t.pops coreProgram rd = Hints.batchPushes h) ∧
        t.Every (ExactAt coreProgram rd)) (aggB fs SB SK m) :=
  (aggregate_claims_completeAtTBRW fs cert SB SK h26 h27 hm1 hm16 hcl hrl hb tk hcw htabs htR hdst
    (fun _ => True) (fun b0 Lk hM => (completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
      (fun rd hfr hm => agg_l25 hfr (by omega) hcl (hM rd hm)) 16 fun rd t hn hv hb => by
        have := h25 rd t _ [] hn (loopPre_gen (by omega) (by omega) _) hv hb
        simp only [List.getD_cons_succ, List.getD_cons_zero] at this
        rwa [logG_gen_pow (by omega)] at this).toDTB)
    (fun _ => True) fun b0 Lk hM => (completeAt_of_rel_pureBatF aggPure (by simp [aggPureSet])
      (fun rd hfr hm => agg_bs hfr hcl hrl (hM rd hm)) 16
      (fun rd t hn hv hb => hbs rd t _ _ hn hv hb)).toDTB).mono le_rfl fun _ _ h => h.1


end
end LeanVM.Guest.B1.Main

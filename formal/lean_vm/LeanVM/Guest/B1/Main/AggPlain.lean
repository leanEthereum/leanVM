/-
  LeanVM.Guest.B1.Main.AggPlain

  `aggregate_claims`' tree reads, but its token loads, only its caller's words or its own `HeapBuf`s off the absorbing
  table's token cells (`Tree.PlainIn`).
-/

module

public import LeanVM.Guest.B1.Main.AggPlainL
import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.Value.FieldBits

/-!
# `aggregate_claims`' plain reads

`AggX R p2 m`: a word of the caller's region `R`, or a word of `aggregate_claims`' `HeapBuf`s from `p2` but a row's
token cell of the absorbing table. Every read of a valid tree of honest shape but a token load is one (`agg_plainAt`):
the node's own reads through its buffers' pointers, the caller's claims, the window tables and the deferred claim, its
callees' by `l0_plain`, `l1_plain`, `bs_plainAt`, `l2_plain`, the records loaded back as the absorbing loop stored
them. Its token accesses are the absorbing table's rows' (`agg_accs`), so a read of its buffers is off them
(`agg_plainIn`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Guest.B1 (gpow_ptr plainAt_node)
open LeanVM.Node

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The words `aggregate_claims` reads**: the caller's region `R`, or a word of its `HeapBuf`s from `p2` but the
absorbing table's token cells. -/
def AggX (R : ℕ → Prop) (p2 m i : ℕ) : Prop :=
  R i ∨ ∃ o < (aggSizes m).sum, i = p2 + o ∧ ∀ c ≤ m, o ≠ 47 + m + m + 9 * c

theorem aggSizes_sum (m : ℕ) : (aggSizes m).sum = 105 + 14 * m := by
  simp only [aggSizes, List.sum_cons, List.sum_nil]; omega

theorem aggX_own {R : ℕ → Prop} {p2 m o : ℕ} (ho : o < 105 + 14 * m) (hne : ∀ c ≤ m, o ≠ 47 + m + m + 9 * c) :
    AggX R p2 m (p2 + o) :=
  Or.inr ⟨o, by rw [aggSizes_sum]; exact ho, rfl, hne⟩

/-- A word of sizes `bufs` from `b` lies in one of them. -/
theorem mem_bases_of : ∀ (bufs : List ℕ) (b i : ℕ), b ≤ i → i < b + bufs.sum →
    ∃ q ∈ bufs.zip (bases b bufs), q.2 ≤ i ∧ i < q.2 + q.1
  | [], b, i, h1, h2 => by simp at h2; omega
  | s :: ss, b, i, h1, h2 => by
    by_cases hs : i < b + s
    · exact ⟨(s, b), by simp [bases], h1, by simpa [Nat.add_comm] using hs⟩
    · obtain ⟨q, hq, hq1, hq2⟩ := mem_bases_of ss (b + s) i (by omega) (by simp at h2; omega)
      exact ⟨q, by simp only [bases, List.zip_cons_cons, List.mem_cons]; exact Or.inr hq, hq1, hq2⟩

/-! ## The node -/

/-- `aggregate_claims`' loads but its tokens: the messages, row `0`'s and row `m`'s rate words, the window tables, the
first and last records, the point, the point plus one, the first and last weights, the deferred claim. -/
def aggPtrs : List (V × ℕ × ℕ) :=
  [(.n 6, 0, 47), (.n 32, 1, 9), (.n 40, 1, 9), (.n 71, 0, 1), (.n 79, 0, 1), (.n 88, 0, 1), (.n 97, 0, 1),
    (.n 106, 0, 1), (.n 115, 0, 1), (.n 129, 0, 2), (.n 136, 1, 2), (.n 138, 0, 23), (.n 143, 0, 23), (.n 215, 0, 1),
    (.n 220, 0, 1), (.n 4, 0, 24)]

/-- The atoms giving `aggregate_claims`' pointers, its loops' guards and first counters, its sumcheck's messages. -/
def aggPlAtoms : List Atom :=
  [.const (.n 33) (word 1 0), .add (.n 34) (.n 33) (.n 0), .const (.n 35) (word 1 0), .mul (.n 36) (.n 0) (.n 0),
    .mul (.n 37) (.n 36) (.n 36), .mul (.n 38) (.n 37) (.n 37), .mul (.n 39) (.n 38) (.n 0),
    .mul (.n 40) (.n 32) (.n 39), .mul (.n 71) (.n 5) (.n 66), .mul (.n 79) (.n 5) (.n 65),
    .mul (.n 88) (.n 5) (.n 64), .mul (.n 97) (.n 5) (.n 63), .mul (.n 106) (.n 5) (.n 62),
    .mul (.n 115) (.n 5) (.n 61), .const (.n 132) (word 1 0), .add (.n 133) (.n 132) (.n 0),
    .const (.n 134) (word 1 0), .mul (.n 135) (.n 0) (.n 0), .mul (.n 136) (.n 129) (.n 135),
    .const (.n 139) (word 2 0), .mul (.n 140) (.n 6) (.n 139), .const (.n 217) (word 1 0),
    .add (.n 218) (.n 217) (.n 0), .const (.n 219) (word 1 0), .mul (.n 220) (.n 215) (.n 0)]

theorem agg_plStatic : aggP.all (readsRng (tkIn acToks) aggPtrs) = true ∧
    aggPlAtoms.all (fun a => atomIn a aggP) = true ∧
    sAllocsSt aggP = [.n 6, .n 8, .n 9, .n 32, .n 129, .n 138, .n 143, .n 215] ∧
    (fn% «aggregate_claims»).params = (List.range 6).map V.n ∧
    stAccs (fun v => tkIn bsToks v) ((fn% «batch_sumcheck__L23»).params.filter fun v => tkIn bsToks v) bsBody =
      [] := by
  decide +kernel

/-- **A valid sumcheck tree accesses no token cell.** -/
theorem bs_accs {rd : Reader} {t : Memory.Tree} {args rets : List E} (hn : t.name = fn_idx% «batch_sumcheck__L23»)
    (hv : t.Valid coreProgram rd args rets) : t.accs coreProgram guestTk = [] := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  simp only [Tree.name] at hn
  subst hn
  rw [accs_straight find_bs bs_body_eq bs_kstatic.1, funext aggKinds_guest.bs, agg_plStatic.2.2.2.2]
  rfl

set_option linter.constructorNameAsVariable false in
/-- **A valid `aggregate_claims` tree of honest shape**, placed at `p`, on `m` children whose public inputs, claims
and deferred claim's cells lie in `R` from `g^aP`, `g^aF`, `g^aC`, `g^ds`, and whose window tables do: its reads but
its token loads are words of `AggX`, its token accesses the absorbing table's rows'. -/
theorem agg_plainAt {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} {h : BatchingHints}
    {R : ℕ → Prop} {aP aF aC ds : ℕ} {tabs : E}
    (hRP : ∀ j < 2 * m, R (aP + j)) (hRF : ∀ j < 24 * m, R (aF + j)) (hRC : ∀ j < 24 * m, R (aC + j))
    (hRD : ∀ j < 24, R (ds + j))
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ R i)
    {rd : Reader} {t : Memory.Tree} {rets : List E} {p : ℕ × ℕ}
    (hv : t.Valid coreProgram rd [gen ^ m, gen ^ aP, gen ^ aF, gen ^ aC, gen ^ ds, tabs] rets)
    (hp : t.Placed coreProgram fs cert p) (hH : aggHonest m cs h t) :
    t.PlainAt coreProgram guestTk (AggX R p.2 m) ∧
      ∀ a ∈ t.accs coreProgram guestTk, ∃ c ≤ m, a.2 = addressOfIndex (p.2 + (47 + m + m) + 9 * c) := by
  obtain ⟨σ, ks, rfl, hQ, -, -, -⟩ := hH
  have hnode := (placed_node.mp hp).1
  obtain ⟨fn, hf, hpar, es, vs, hw, -, hes, hk⟩ := hv
  rw [find_aggregate_claims, Option.some.injEq] at hf
  subst hf
  obtain ⟨hes0, -⟩ := walk_straight_eq aggP_straight (agg_shape ▸ hw)
  subst hes0
  have hev : (Memory.Tree.node fn_idx% «aggregate_claims» σ (aggSizes m) ks).events coreProgram =
      aggP.flatMap (slEvs σ) := Memory.events_node find_aggregate_claims hw
  obtain ⟨rg, ai, alc, par, -⟩ := agg_plStatic
  rw [par] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpar
  -- the buffers
  have hal := hnode.1
  rw [hev, allocDsts_straight aggP_straight, alc] at hal
  simp only [aggSizes, bases, List.map_cons, List.map_nil, List.cons.injEq, ← gen_pow_eq_ofK, and_true] at hal
  obtain ⟨b6, b8, b9, b32, b129, b138, b143, b215⟩ := hal
  -- the path's atoms
  have hat : ∀ a ∈ aggPlAtoms, a.Holds rd σ := fun a ha =>
    hes _ (atom_mem_slEvs (atomIn_sound (List.all_eq_true.mp ai a ha)))
  simp only [aggPlAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat
  obtain ⟨c33, e34, c35, e36, e37, e38, e39, e40, e71, e79, e88, e97, e106, e115, c132, e133, c134, e135, e136,
    c139, e140, c217, e218, c219, e220⟩ := hat
  have hm' : m < 2 ^ 64 - 1 := by omega
  have v40 : σ (.n 40) = gen ^ (p.2 + 47 + m + m + 9 * m) := by
    rw [e40, e39, e38, e37, e36, b32, p0, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (gen ^ ·) (by omega)
  have v136 : σ (.n 136) = gen ^ (p.2 + 47 + m + m + 9 * (m + 1) + 2 * m) := by
    rw [e136, e135, b129, p0, ← pow_add, ← pow_add]; exact congrArg (gen ^ ·) (by omega)
  have v140 : σ (.n 140) = gen ^ (p.2 + 1) := by rw [e140, c139, word_gen, b6, pow_succ]
  have v220 : σ (.n 220) = gen ^ (p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + m) := by
    rw [e220, b215, p0, ← pow_add]
  have one : (1 : E) = gen ^ 0 := (pow_zero gen).symm
  have hguard : (word 1 0 : E) + gen ^ m ≠ 0 := by
    rw [word_one, Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff hm']; omega
  -- the window tables
  obtain ⟨hwin, htop⟩ := hQ.2.2.1
  have hw5 : ∀ (v : V) (e : ℕ), σ v = gen ^ e → e < 2 ^ 11 → ∀ k, 0 ≤ k → k < 1 →
      ∃ i, (σ (.n 5) * σ v).limb 0 * addressOfIndex k = addressOfIndex i ∧ AggX R p.2 m i := by
    intro v e hv he k _ hk
    obtain rfl : k = 0 := by omega
    obtain ⟨i, hi, hR⟩ := htR e he
    exact ⟨i, by rw [p5, hv]; exact hi, Or.inl hR⟩
  -- the node's own reads
  have hown : ∀ e ∈ (Memory.Tree.node fn_idx% «aggregate_claims» σ (aggSizes m) ks).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «aggregate_claims») σ, ∃ i, A = addressOfIndex i ∧ AggX R p.2 m i := by
    rw [hev, funext aggKinds_guest.agg]
    refine plain_rng rg fun q hq k h1 h2 => ?_
    simp only [aggPtrs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at h1 h2 ⊢
    · exact rng_gpow b6 (fun k _ h2 => aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow b32 (fun k h1 h2 => by
        rw [show p.2 + 47 + m + m + k = p.2 + (47 + m + m + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow v40 (fun k h1 h2 => by
        rw [show p.2 + 47 + m + m + 9 * m + k = p.2 + (47 + m + m + 9 * m + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · rw [e71]
      refine hw5 _ _ htop ?_ k h1 h2
      have := gcV_zero_lt (b := 2) (by rw [gcW_two, gcTop_two]) (σ (pv 10))
      rw [gcTop_two] at this
      omega
    · rw [e79]; exact hw5 _ _ (hwin 4 (by omega)) (Nat.mod_lt _ (by positivity)) k h1 h2
    · rw [e88]; exact hw5 _ _ (hwin 3 (by omega)) (Nat.mod_lt _ (by positivity)) k h1 h2
    · rw [e97]; exact hw5 _ _ (hwin 2 (by omega)) (Nat.mod_lt _ (by positivity)) k h1 h2
    · rw [e106]; exact hw5 _ _ (hwin 1 (by omega)) (Nat.mod_lt _ (by positivity)) k h1 h2
    · rw [e115]; exact hw5 _ _ (hwin 0 (by omega)) (Nat.mod_lt _ (by positivity)) k h1 h2
    · exact rng_gpow b129 (fun k _ h2 => by
        rw [show p.2 + 47 + m + m + 9 * (m + 1) + k = p.2 + (47 + m + m + 9 * (m + 1) + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow v136 (fun k h1 h2 => by
        rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * m + k = p.2 + (47 + m + m + 9 * (m + 1) + 2 * m + k) by
          omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow b138 (fun k _ h2 => by
        rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + k =
          p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow b143 (fun k _ h2 => by
        rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + k =
          p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow b215 (fun k _ h2 => by
        rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + k =
          p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow v220 (fun k _ h2 => by
        rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + m + k =
          p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + m + k) by omega]
        exact aggX_own (by omega) fun c _ => by omega) k h1 h2
    · exact rng_gpow p4 (fun k _ h2 => Or.inl (hRD k h2)) k h1 h2
  -- the callees
  have hcalls := (straight_parts σ _ aggP_straight).2.2.2
  rw [aggP_calls] at hcalls
  simp only [List.map_cons, List.map_nil, mkCall] at hcalls
  rw [hcalls] at hk
  match ks, hk with
  | [], hk => exact hk.elim
  | [_], hk => exact hk.2.2.elim
  | [_, _], hk => exact hk.2.2.2.2.elim
  | [_, _, _], hk => exact hk.2.2.2.2.2.2.elim
  | _ :: _ :: _ :: _ :: _ :: _, hk => exact hk.2.2.2.2.2.2.2.2.elim
  | [k0, k1, k2, k3], hk =>
  obtain ⟨hn0, hv0, hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
  obtain ⟨hl1, -⟩ := loop_noTok (tk := guestTk) agg_loops_static.1 aggKinds_guest.l1 (by decide)
    agg_loops_static.2.2.1 agg_loops_static.2.2.2.2.1 (c := ⟨_, _, _, _⟩) rfl hn1 hv1
  obtain ⟨hl3, -⟩ := loop_noTok (tk := guestTk) agg_loops_static.2.1 aggKinds_guest.l2 (by decide)
    agg_loops_static.2.2.2.1 agg_loops_static.2.2.2.2.2 (c := ⟨_, _, _, _⟩) rfl hn3 hv3
  have g34 : σ (pv 6) ≠ 0 := by show σ (.n 34) ≠ 0; rw [e34, c33, p0]; exact hguard
  have g133 : σ (pv 27) ≠ 0 := by show σ (.n 133) ≠ 0; rw [e133, c132, p0]; exact hguard
  have g218 : σ (pv 38) ≠ 0 := by show σ (.n 218) ≠ 0; rw [e218, c217, p0]; exact hguard
  simp only [g34, g133, g218, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
    List.map_nil] at hv0 hv1 hv2 hv3
  have a0 : [σ (pv 7), σ (prm 0), σ (pv 5), σ (prm 2), σ (pv 2), σ (prm 3), σ (pv 3), σ (prm 1)] =
      [gen ^ 0, gen ^ m, gen ^ (p.2 + 47 + m + m), gen ^ aF, gen ^ (p.2 + 47), gen ^ aC, gen ^ (p.2 + 47 + m),
        gen ^ aP] := by
    show [σ (.n 35), σ (.n 0), σ (.n 32), σ (.n 2), σ (.n 8), σ (.n 3), σ (.n 9), σ (.n 1)] = _
    rw [c35, word_one, one, p0, b32, p2, b8, p3, b9, p1]
  rw [a0] at hv0
  obtain ⟨hP0, hA0, hM0⟩ := l0_plain (X := AggX R p.2 m) hm'
    (fun c hc k h1 h2 h9 => by
      rw [show p.2 + 47 + m + m + 9 * c + k = p.2 + (47 + m + m + 9 * c + k) by omega]
      exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc k hk => Or.inl (by rw [Nat.add_assoc]; exact hRF _ (by omega)))
    (fun c hc => by rw [Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc k hk => Or.inl (by rw [Nat.add_assoc]; exact hRC _ (by omega)))
    (fun c hc => by rw [Nat.add_assoc, Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc k hk => Or.inl (by rw [Nat.add_assoc]; exact hRP _ (by omega)))
    0 k0 (by omega) hn0 hv0
  have hF : ∀ c < m, LoadHolds rd (gen ^ (p.2 + 47 + c)) 0 (gen ^ (aF + 24 * c)) := fun c hc =>
    (hM0 c (Nat.zero_le _) hc).1
  have hC : ∀ c < m, LoadHolds rd (gen ^ (p.2 + 47 + m + c)) 0 (gen ^ (aC + 24 * c)) := fun c hc =>
    (hM0 c (Nat.zero_le _) hc).2
  have a1 : [σ (pv 28), σ (prm 0), σ (pv 26), σ (pv 2), σ (pv 3), σ (pv 24), σ (pv 9)] =
      [gen ^ 0, gen ^ m, gen ^ (p.2 + 47 + m + m + 9 * (m + 1)), gen ^ (p.2 + 47), gen ^ (p.2 + 47 + m),
        σ (pv 24), σ (pv 9)] := by
    show [σ (.n 134), σ (.n 0), σ (.n 129), σ (.n 8), σ (.n 9), σ (pv 24), σ (pv 9)] = _
    rw [c134, word_one, one, p0, b129, b8, b9]
  rw [a1] at hv1
  have hP1 := l1_plain (X := AggX R p.2 m) hm'
    (fun c hc k hk => by
      rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * c + k = p.2 + (47 + m + m + 9 * (m + 1) + 2 * c + k) by omega]
      exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc => by rw [Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc => Or.inl (by rw [Nat.add_assoc]; exact hRF _ (by omega)))
    (fun c hc => by rw [Nat.add_assoc, Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc => Or.inl (by rw [Nat.add_assoc]; exact hRC _ (by omega)))
    hF hC 0 k1 (by omega) hn1 hv1
  have a2 : [σ (pv 11), σ (pv 32), σ (pv 30), σ (pv 31), σ (prm 5)] =
      [σ (pv 11), gen ^ (p.2 + 1), σ (pv 30), gen ^ (p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1)), σ (prm 5)] := by
    show [σ (pv 11), σ (.n 140), σ (pv 30), σ (.n 138), σ (prm 5)] = _
    rw [v140, b138]
  rw [a2] at hv2
  have hP2 := bs_plainAt (X := AggX R p.2 m)
    (fun k hk => by rw [Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun k hk => by
      rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + k = p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + k)
        by omega]
      exact aggX_own (by omega) fun c' _ => by omega) hn2 hv2
  have a3 : [σ (pv 39), σ (prm 0), σ (pv 2), σ (pv 3), σ (pv 35), σ (pv 26), σ (pv 37), σ (pv 9)] =
      [gen ^ 0, gen ^ m, gen ^ (p.2 + 47), gen ^ (p.2 + 47 + m),
        gen ^ (p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23), gen ^ (p.2 + 47 + m + m + 9 * (m + 1)),
        gen ^ (p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23), σ (pv 9)] := by
    show [σ (.n 219), σ (.n 0), σ (.n 8), σ (.n 9), σ (.n 143), σ (.n 129), σ (.n 215), σ (pv 9)] = _
    rw [c219, word_one, one, p0, b8, b9, b143, b129, b215]
  rw [a3] at hv3
  have hP3 := l2_plain (X := AggX R p.2 m) hm'
    (fun k hk => by
      rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + k =
        p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + k) by omega]
      exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc => by rw [Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc k hk => Or.inl (by rw [Nat.add_assoc]; exact hRF _ (by omega)))
    (fun c hc => by rw [Nat.add_assoc, Nat.add_assoc]; exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc k hk => Or.inl (by rw [Nat.add_assoc]; exact hRC _ (by omega)))
    (fun c hc => by
      rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * c = p.2 + (47 + m + m + 9 * (m + 1) + 2 * c) by omega]
      exact aggX_own (by omega) fun c' _ => by omega)
    (fun c hc => by
      rw [show p.2 + 47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + c =
        p.2 + (47 + m + m + 9 * (m + 1) + 2 * (m + 1) + 23 + 23 + c) by omega]
      exact aggX_own (by omega) fun c' _ => by omega)
    hF hC 0 k3 (by omega) hn3 hv3
  refine ⟨plainAt_node hown fun k hk => ?_, fun a ha => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    exacts [hP0, hP1, hP2, hP3]
  · obtain ⟨-, -, -, -, hst, -⟩ := agg_kstatic
    have hr0 : (σ (.n 32)).limb 0 * addressOfIndex 0 = rowA (p.2 + 47 + m + m) 0 := by rw [gpow_ptr b32]; rfl
    have hrm : (σ (.n 40)).limb 0 * addressOfIndex 0 = rowA (p.2 + 47 + m + m) m := by
      rw [gpow_ptr v40]; rfl
    have hacc : (Memory.Tree.node fn_idx% «aggregate_claims» σ (aggSizes m) [k0, k1, k2, k3]).accs coreProgram
        guestTk = aggAccs (p.2 + 47 + m + m) m := by
      rw [accs_straight find_aggregate_claims agg_shape aggP_straight, funext aggKinds_guest.agg, hst]
      simp only [Tree.accsKids, expandAccs, ldAddr, hr0, hrm, hA0, hl1, bs_accs hn2 hv2, hl3, List.append_nil,
        aggAccs, Nat.sub_zero]
    rw [hacc] at ha
    obtain ⟨c, hcm, hc⟩ := aggAccs_rows ha
    exact ⟨c, hcm, by rw [hc, rowA]; exact congrArg addressOfIndex (by omega)⟩

/-- **A valid placed `aggregate_claims` tree of honest shape reads in its caller's region or off its token cells**, on
`m` children whose public inputs, claims and deferred claim's cells lie in `R` from `g^aP`, `g^aF`, `g^aC`, `g^ds`,
and whose window tables do. -/
theorem agg_plainIn {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} {h : BatchingHints}
    {R : ℕ → Prop} {aP aF aC ds : ℕ} {tabs : E}
    (hRP : ∀ j < 2 * m, R (aP + j)) (hRF : ∀ j < 24 * m, R (aF + j)) (hRC : ∀ j < 24 * m, R (aC + j))
    (hRD : ∀ j < 24, R (ds + j))
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ R i)
    {rd : Reader} {t : Memory.Tree} {rets : List E} {p : ℕ × ℕ}
    (hv : t.Valid coreProgram rd [gen ^ m, gen ^ aP, gen ^ aF, gen ^ aC, gen ^ ds, tabs] rets)
    (hp : t.Placed coreProgram fs cert p) (hH : aggHonest m cs h t) : t.PlainIn coreProgram guestTk R := by
  obtain ⟨hpl, hacc⟩ := agg_plainAt hm1 hm16 hRP hRF hRC hRD htR hv hp hH
  obtain ⟨σ, ks, rfl, -⟩ := hH
  have hnode := (placed_node.mp hp).1
  intro A hA
  obtain ⟨i, rfl, hX⟩ := hpl A hA
  rcases hX with hR | ⟨o, ho, rfl, hne⟩
  · exact Or.inl ⟨_, rfl, hR⟩
  · rw [aggSizes_sum] at ho
    refine Or.inr ⟨?_, fun hT => ?_⟩
    · obtain ⟨q, hq, h1, h2⟩ := mem_bases_of (aggSizes m) p.2 (p.2 + o) (by omega) (by rw [aggSizes_sum]; omega)
      rcases ownData_addrs hnode (Or.inl ⟨q, hq, h1, h2⟩) with h | h
      · exact Or.inl (bufAddrs_node.mpr (Or.inl h))
      · exact Or.inr (runAddrs_node.mpr (Or.inl h))
    · obtain ⟨c, hcm, hc⟩ := hacc _ hT
      have := gpow_eq_win (a := p.2) hc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      exact hne c hcm (by omega)

end
end LeanVM.Guest.B1.Main

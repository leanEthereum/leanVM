/-
  LeanVM.Guest.B1.Main.AggPlainL

  `aggregate_claims`' callees read, but their token loads, only through their pointers' word ranges: the absorbing
  loop its rows' rate words, its records and its child's words, the other loops their records and the claims those
  records point at, the sumcheck its messages and its point.
-/

module

public import LeanVM.Guest.B1.Main.AggKindsGuest
public import LeanVM.Guest.B1.Common.PlainFlat
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `aggregate_claims`' callees' plain reads

`readsRng tkf ptrs s`: the statement reads memory, but at a token load, only through a pointer of `ptrs` within its
range of words, and runs no frame address. `plain_rng`: on a block so, each pointer's range in `X` (`RngIn`), every
read is a word of `X`. `loop_parts`: a valid node of a straight loop body whose one call is itself.

Each loop from iteration `c` on (`l0_plain`, `l1_plain`, `l2_plain`) and the sumcheck (`bs_plainAt`) read in `X` when
the words they read through their pointers are in `X`. The absorbing loop besides accesses `l0Accs` and stores each
child's claims' pointers in the records `fresh_row`, `carried_row` (`LoadHolds`), which the other loops load.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.EndExec (guestTk)
open LeanVM.Guest.B1 (atom_of_plainAddrs gpow_ptr plainAt_node plainAt_phantom)

@[expose] public section

/-! ## Reads through pointer ranges -/

/-- A pointer `p`'s words `lo … hi - 1` within one of `ptrs`' ranges. -/
def inRng (ptrs : List (V × ℕ × ℕ)) (p : V) (lo hi : ℕ) : Bool :=
  ptrs.any fun q => q.1 == p && decide (q.2.1 ≤ lo) && decide (hi ≤ q.2.2)

/-- A hint's heap words within `ptrs`' ranges. -/
def destRng (ptrs : List (V × ℕ × ℕ)) : Dest → Bool
  | .stack _ => true
  | .heap p off len => inRng ptrs p off (off + len)

/-- A hint's memory words within `ptrs`' ranges. -/
def hintRng (ptrs : List (V × ℕ × ℕ)) : Hint → Bool
  | .witness _ d | .bits _ _ _ d | .bitsExp _ _ d | .digitsExp _ _ _ _ _ _ d | .windowsExp _ _ _ _ d => destRng ptrs d
  | .log2Ceil b _ _ _ => destRng ptrs b
  | _ => true

/-- **A statement reading through `ptrs`' ranges**: a load not of a token value (`tkf`) within a range, a hint's
words likewise, no frame run. -/
def readsRng (tkf : V → Bool) (ptrs : List (V × ℕ × ℕ)) : Stmt → Bool
  | .atom (.load d p off) => tkf d || inRng ptrs p off (off + 1)
  | .atom (.hint h) => hintRng ptrs h
  | .atom (.frameAddr _ run) => run.isEmpty
  | _ => true

/-- **Pointers' ranges in `X`**: each word of each range of `ptrs` at `σ` a word of `X`. -/
def RngIn (σ : Val) (X : ℕ → Prop) (ptrs : List (V × ℕ × ℕ)) : Prop :=
  ∀ q ∈ ptrs, ∀ k, q.2.1 ≤ k → k < q.2.2 → ∃ i, (σ q.1).limb 0 * addressOfIndex k = addressOfIndex i ∧ X i

/-- A range through a pointer `g^b`, its words `b + k` in `X`. -/
theorem rng_gpow {σ : Val} {X : ℕ → Prop} {p : V} {b lo hi : ℕ} (h : σ p = gen ^ b)
    (hX : ∀ k, lo ≤ k → k < hi → X (b + k)) :
    ∀ k, lo ≤ k → k < hi → ∃ i, (σ p).limb 0 * addressOfIndex k = addressOfIndex i ∧ X i :=
  fun k h1 h2 => ⟨b + k, gpow_ptr h k, hX k h1 h2⟩

theorem inRng_sound {ptrs : List (V × ℕ × ℕ)} {σ : Val} {X : ℕ → Prop} (hX : RngIn σ X ptrs) {p : V} {lo hi : ℕ}
    (h : inRng ptrs p lo hi = true) {k : ℕ} (h1 : lo ≤ k) (h2 : k < hi) :
    ∃ i, (σ p).limb 0 * addressOfIndex k = addressOfIndex i ∧ X i := by
  simp only [inRng, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨q, hq, ⟨rfl, hlo⟩, hhi⟩ := h
  exact hX q hq k (by omega) (by omega)

theorem destRng_sound {ptrs : List (V × ℕ × ℕ)} {σ : Val} {X : ℕ → Prop} (hX : RngIn σ X ptrs) {d : Dest}
    (hd : destRng ptrs d = true) : ∀ A ∈ d.heapAddrs σ, ∃ i, A = addressOfIndex i ∧ X i := by
  intro A hA
  cases d with
  | stack _ => simp [Dest.heapAddrs] at hA
  | heap p off len =>
    simp only [Dest.heapAddrs, List.mem_map, List.mem_range] at hA
    obtain ⟨k, hk, rfl⟩ := hA
    exact inRng_sound hX hd (k := off + k) (by omega) (by omega)

/-- **A block reading through pointers' ranges in `X`** reads words of `X`, but at its token loads. -/
theorem plain_rng {tkf : V → Bool} {ptrs : List (V × ℕ × ℕ)} {σ : Val} {X : ℕ → Prop} {l : List Stmt}
    (hp : l.all (readsRng tkf ptrs) = true) (hX : RngIn σ X ptrs) :
    ∀ e ∈ l.flatMap (slEvs σ), ∀ A ∈ e.plainAddrs tkf σ, ∃ i, A = addressOfIndex i ∧ X i := by
  intro e he A hA
  obtain ⟨a, rfl⟩ := atom_of_plainAddrs hA
  have hs := List.all_eq_true.mp hp _ (mem_atoms_of_slEvs he)
  cases a with
  | load d p off =>
    simp only [Ev.plainAddrs] at hA
    split at hA
    · exact (List.not_mem_nil hA).elim
    · rename_i hd
      rw [List.mem_singleton] at hA
      subst hA
      simp only [readsRng, Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · exact absurd hs hd
      · exact inRng_sound hX hs le_rfl (Nat.lt_succ_self off)
  | hint h =>
    simp only [Ev.plainAddrs] at hA
    simp only [readsRng] at hs
    cases h <;> simp only [hintRng] at hs <;> simp only [Core.Hint.heapAddrs] at hA <;>
      first | exact (List.not_mem_nil hA).elim | exact destRng_sound hX hs A hA
  | frameAddr p run =>
    simp only [readsRng, List.isEmpty_iff] at hs
    subst hs
    simp [Ev.plainAddrs, atomEqns] at hA
  | rangeCheck => simp [Ev.plainAddrs] at hA
  | touch => simp [Ev.plainAddrs] at hA
  | _ => simp [Ev.plainAddrs, atomEqns] at hA

/-! ## Straight loops -/

/-- **A valid node of a straight loop body calling itself under the guard `g`**: its parameters its arguments, its
events its block's, its atoms holding, its one callee the next iteration's tree or a phantom. -/
theorem loop_parts {L : FnId} {fn : Fn} {pre : List Stmt} (hf : coreProgram.find? L = some fn)
    (hb : fn.body = pre ++ [.ret []]) (hs : pre.all Stmt.straight = true) {g : V} {nargs : List V}
    (hc : pre.filterMap Stmt.callS = [(some g, L, nargs, [])]) {rd : Reader} {σ : Val} {bufs : List ℕ}
    {kids : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node L σ bufs kids).Valid coreProgram rd args rets) :
    fn.params.map σ = args ∧ (Memory.Tree.node L σ bufs kids).events coreProgram = pre.flatMap (slEvs σ) ∧
      (∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) ∧ ∃ k, kids = [k] ∧ k.name = L ∧
        (σ g = 0 → ∃ f σ', k = .phantom f σ') ∧ (σ g ≠ 0 → k.Valid coreProgram rd (nargs.map σ) []) := by
  obtain ⟨fn', hf', hp, es, vs, hw, -, hes, hk⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hw' : walk σ fn.body = .ret (pre.flatMap (slEvs σ)) [] := by rw [hb]; exact walk_straight σ [] pre hs
  rw [hw', Out.ret.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  refine ⟨hp, Memory.events_node hf hw', fun a ha => hes _ (atom_mem_slEvs ha), ?_⟩
  rw [(straight_parts σ _ hs).2.2.2, hc] at hk
  simp only [List.map_cons, List.map_nil, mkCall] at hk
  obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
  · exact hk.elim
  · obtain ⟨hkn, hkv, -⟩ := hk
    refine ⟨k, rfl, hkn, fun h0 => ?_, fun h0 => ?_⟩
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
      exact hkv.1
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hkv
      exact hkv
  · exact hk.2.2.elim

/-- A loop's guard `g^c · g + g^m` is zero exactly at its last iteration. -/
theorem guard_eq_zero {c m : ℕ} (hc : c < m) (hm : m < 2 ^ 64 - 1) : gen ^ c * gen + gen ^ m = 0 ↔ c + 1 = m := by
  rw [e_add_eq_zero_iff, ← pow_succ]
  exact ⟨gen_pow_inj (by omega) hm, fun h => by rw [h]⟩

/-! ## The absorbing loop -/

/-- The absorbing loop's loads but its tokens: row `c`'s rate words and row `c + 1`'s, child `c`'s fresh claim, its
records, its carried claim, its public input. -/
def l0Ptrs : List (V × ℕ × ℕ) :=
  [(.n 12, 1, 9), (.n 12, 10, 18), (.n 36, 0, 24), (.n 37, 0, 1), (.n 43, 0, 24), (.n 44, 0, 1), (.n 45, 0, 1),
    (.n 49, 1, 2)]

/-- The records' pointers and their stores. -/
def l0PlAtoms : List Atom :=
  [.mul (.n 37) (.n 4) (.n 0), .mul (.n 44) (.n 6) (.n 0), .load (.n 36) (.n 37) 0, .load (.n 43) (.n 44) 0]

theorem l0_plStatic : l0P.all (readsRng (tkIn l0Toks) l0Ptrs) = true ∧ l0PlAtoms.all (fun a => atomIn a l0P) = true :=
  by decide +kernel

/-- **An iteration of the absorbing loop**, at the counter `g^c` on the absorbing table at `g^bA`, the records at
`g^bF`, `g^bC`, the claims at `g^aF`, `g^aC`, the public inputs at `g^aP`: its reads in `X` when the words it reads
are; it stores child `c`'s claims' pointers in its records; it reads row `c`'s token cell and stores row `c + 1`'s;
its callee the next iteration's tree, a phantom after the last. -/
theorem l0_step {m bA aF bF aC bC aP c : ℕ} (hc : c < m) (hm : m < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hXA : ∀ k, 1 ≤ k → k < 18 → k ≠ 9 → X (bA + 9 * c + k)) (hXF : ∀ k < 24, X (aF + 24 * c + k))
    (hXf : X (bF + c)) (hXC : ∀ k < 24, X (aC + 24 * c + k)) (hXc : X (bC + c))
    (hXP : ∀ k < 2, X (aP + 2 * c + k)) {rd : Reader} {σ : Val} {bufs : List ℕ} {kids : List Memory.Tree}
    {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ bufs kids).Valid coreProgram rd
      [gen ^ c, gen ^ m, gen ^ bA, gen ^ aF, gen ^ bF, gen ^ aC, gen ^ bC, gen ^ aP] rets) :
    (∀ e ∈ (Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ bufs kids).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «aggregate_claims_loop0») σ, ∃ i, A = addressOfIndex i ∧ X i) ∧
    LoadHolds rd (gen ^ (bF + c)) 0 (gen ^ (aF + 24 * c)) ∧ LoadHolds rd (gen ^ (bC + c)) 0 (gen ^ (aC + 24 * c)) ∧
    ∃ k, kids = [k] ∧ (Memory.Tree.node fn_idx% «aggregate_claims_loop0» σ bufs kids).accs coreProgram guestTk =
      (false, rowA bA c) :: (true, rowA bA (c + 1)) :: k.accs coreProgram guestTk ∧
      k.name = fn_idx% «aggregate_claims_loop0» ∧ (c + 1 = m → ∃ f σ', k = .phantom f σ') ∧
      (c + 1 < m → k.Valid coreProgram rd
        [gen ^ (c + 1), gen ^ m, gen ^ bA, gen ^ aF, gen ^ bF, gen ^ aC, gen ^ bC, gen ^ aP] []) := by
  have hv0 := hv
  obtain ⟨hp, hev, hat, k, rfl, hkn, hk0, hk1⟩ :=
    loop_parts find_aggregate_claims_loop0 l0_body_eq l0P_straight l0P_calls hv
  rw [l0_params] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hp
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := hv0
  rw [find_aggregate_claims_loop0, Option.some.injEq] at hf'
  subst hf'
  obtain ⟨p12, p36, p43, p45, p49⟩ := l0_ptrs hw hes
  obtain ⟨-, e239, e241⟩ := l0_facts hw hes
  have hpl := l0_plStatic
  have hat' : ∀ a ∈ l0PlAtoms, a.Holds rd σ := fun a ha => hat a (atomIn_sound (List.all_eq_true.mp hpl.2 a ha))
  simp only [l0PlAtoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat'
  obtain ⟨e37, e44, l36, l43⟩ := hat'
  have v12 : σ (.n 12) = gen ^ (bA + 9 * c) := by rw [p12, p2, p0, ← pow_mul, ← pow_add, Nat.mul_comm c]
  have v36 : σ (.n 36) = gen ^ (aF + 24 * c) := by rw [p36, p3, p0, ← pow_mul, ← pow_add, Nat.mul_comm c]
  have v37 : σ (.n 37) = gen ^ (bF + c) := by rw [e37, p4, p0, ← pow_add]
  have v43 : σ (.n 43) = gen ^ (aC + 24 * c) := by rw [p43, p5, p0, ← pow_mul, ← pow_add, Nat.mul_comm c]
  have v44 : σ (.n 44) = gen ^ (bC + c) := by rw [e44, p6, p0, ← pow_add]
  have v45 : σ (.n 45) = gen ^ (aP + 2 * c) := by rw [p45, p7, p0, ← pow_mul, ← pow_add, Nat.mul_comm c]
  have v49 : σ (.n 49) = gen ^ (aP + 2 * c) := by rw [p49, p7, p0, ← pow_mul, ← pow_add, Nat.mul_comm c]
  have htk : guestTk fn_idx% «aggregate_claims_loop0» = fun v => tkIn l0Toks v := funext aggKinds_guest.l0
  have m36 : LoadHolds rd (gen ^ (bF + c)) 0 (gen ^ (aF + 24 * c)) := by rw [v37, v36] at l36; exact l36
  have m43 : LoadHolds rd (gen ^ (bC + c)) 0 (gen ^ (aC + 24 * c)) := by rw [v44, v43] at l43; exact l43
  refine ⟨?_, m36, m43, k, rfl, ?_, hkn, fun hl => ?_, fun hl => ?_⟩
  · rw [hev, htk]
    refine plain_rng hpl.1 fun q hq k h1 h2 => ?_
    simp only [l0Ptrs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 ⊢
    · exact rng_gpow v12 (fun k h1 h2 => hXA k h1 (by omega) (by omega)) k h1 h2
    · exact rng_gpow v12 (fun k h1 h2 => hXA k (by omega) h2 (by omega)) k h1 h2
    · exact rng_gpow v36 (fun k _ h2 => hXF k h2) k h1 h2
    · exact rng_gpow v37 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXf) k h1 h2
    · exact rng_gpow v43 (fun k _ h2 => hXC k h2) k h1 h2
    · exact rng_gpow v44 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXc) k h1 h2
    · exact rng_gpow v45 (fun k _ h2 => hXP k (by omega)) k h1 h2
    · exact rng_gpow v49 (fun k _ h2 => hXP k h2) k h1 h2
  · obtain ⟨-, -, -, -, hst⟩ := l0_kstatic
    have ha0 : (σ (.n 12)).limb 0 * addressOfIndex 0 = rowA bA c := by rw [gpow_ptr v12]; rfl
    have ha9 : (σ (.n 12)).limb 0 * addressOfIndex 9 = rowA bA (c + 1) := by
      rw [gpow_ptr v12, rowA]; ring_nf
    rw [accs_straight find_aggregate_claims_loop0 l0_body_eq l0P_straight, htk, hst]
    simp only [Tree.accsKids, expandAccs, ldAddr, List.append_nil]
    rw [ha0, ha9]
  · refine hk0 ?_
    rw [e239, p0, p1]
    exact (guard_eq_zero hc hm).mpr hl
  · have hne : σ (.n 239) ≠ 0 := by
      rw [e239, p0, p1, Ne, guard_eq_zero hc hm]; omega
    have := hk1 hne
    simp only [List.map_cons, List.map_nil] at this
    rwa [e241, p0, ← pow_succ, p1, p2, p3, p4, p5, p6, p7] at this

/-! ## Loops, iteration by iteration -/

/-- **A loop's iterations from `c` on**: a property of each iteration's tree from the next's. -/
theorem loop_up {m : ℕ} {Vt Q : ℕ → Memory.Tree → Prop}
    (h : ∀ c t, c < m → Vt c t → (∀ k, c + 1 < m → Vt (c + 1) k → Q (c + 1) k) → Q c t) :
    ∀ d c t, c + d + 1 = m → Vt c t → Q c t := by
  intro d
  induction d with
  | zero => intro c t hcd hv; exact h c t (by omega) hv fun k hlt _ => absurd hlt (by omega)
  | succ d ih => intro c t hcd hv; exact h c t (by omega) hv fun k _ hk => ih (c + 1) k (by omega) hk

/-- **The absorbing loop from iteration `c` on** reads in `X` when the words it reads through its pointers are, accesses
`l0Accs`, and stores each child's claims' pointers in its records. -/
theorem l0_plain {m bA aF bF aC bC aP : ℕ} (hm : m < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hXA : ∀ c < m, ∀ k, 1 ≤ k → k < 18 → k ≠ 9 → X (bA + 9 * c + k)) (hXF : ∀ c < m, ∀ k < 24, X (aF + 24 * c + k))
    (hXf : ∀ c < m, X (bF + c)) (hXC : ∀ c < m, ∀ k < 24, X (aC + 24 * c + k)) (hXc : ∀ c < m, X (bC + c))
    (hXP : ∀ c < m, ∀ k < 2, X (aP + 2 * c + k)) {rd : Reader} :
    ∀ c (t : Memory.Tree) {rets : List E}, c < m → t.name = fn_idx% «aggregate_claims_loop0» →
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ bA, gen ^ aF, gen ^ bF, gen ^ aC, gen ^ bC, gen ^ aP] rets →
      t.PlainAt coreProgram guestTk X ∧ t.accs coreProgram guestTk = l0Accs bA c (m - c) ∧
        ∀ c', c ≤ c' → c' < m → LoadHolds rd (gen ^ (bF + c')) 0 (gen ^ (aF + 24 * c')) ∧
          LoadHolds rd (gen ^ (bC + c')) 0 (gen ^ (aC + 24 * c')) := by
  intro c t rets hc hn hv
  refine loop_up (m := m) (Vt := fun c t => t.name = fn_idx% «aggregate_claims_loop0» ∧ ∃ rets,
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ bA, gen ^ aF, gen ^ bF, gen ^ aC, gen ^ bC, gen ^ aP] rets)
    (Q := fun c t => t.PlainAt coreProgram guestTk X ∧ t.accs coreProgram guestTk = l0Accs bA c (m - c) ∧
      ∀ c', c ≤ c' → c' < m → LoadHolds rd (gen ^ (bF + c')) 0 (gen ^ (aF + 24 * c')) ∧
        LoadHolds rd (gen ^ (bC + c')) 0 (gen ^ (aC + 24 * c'))) ?_ (m - c - 1) c t (by omega) ⟨hn, rets, hv⟩
  intro c t hc ⟨hn, rets, hv⟩ ih
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  simp only [Tree.name] at hn
  subst hn
  obtain ⟨hown, m36, m43, k, rfl, hacc, hkn, hk0, hk1⟩ := l0_step hc hm (hXA c hc) (hXF c hc) (hXf c hc)
    (hXC c hc) (hXc c hc) (hXP c hc) hv
  by_cases hl : c + 1 = m
  · obtain ⟨g, σ', rfl⟩ := hk0 hl
    refine ⟨plainAt_node hown fun k hk => ?_, ?_, fun c' h1 h2 => ?_⟩
    · rw [List.mem_singleton] at hk; subst hk; exact plainAt_phantom
    · rw [hacc, accs_phantom, show m - c = 1 by omega]; simp [l0Accs]
    · obtain rfl : c' = c := by omega
      exact ⟨m36, m43⟩
  · obtain ⟨hP, hA, hM⟩ := ih k (by omega) ⟨hkn, [], hk1 (by omega)⟩
    refine ⟨plainAt_node hown fun k' hk => ?_, ?_, fun c' h1 h2 => ?_⟩
    · rw [List.mem_singleton] at hk; subst hk; exact hP
    · rw [hacc, hA, show m - c = (m - (c + 1)) + 1 by omega]; simp [l0Accs, List.range'_succ]
    · by_cases hcc : c' = c
      · subst hcc; exact ⟨m36, m43⟩
      · exact hM c' (by omega) h2

/-! ## The records loop -/

theorem find_l1 : coreProgram.find? fn_idx% «aggregate_claims_loop1» = some fn% «aggregate_claims_loop1» :=
  coreProgram_find?_at (j := idx% «aggregate_claims_loop1») rfl

/-- `aggregate_claims_loop1`'s body but its return. -/
noncomputable def l1P : List Stmt := (fn% «aggregate_claims_loop1»).body.dropLast

theorem l1_last : (fn% «aggregate_claims_loop1»).body.getLast? = some (.ret []) := by kernel_rfl

theorem l1_body_eq : (fn% «aggregate_claims_loop1»).body = l1P ++ [.ret []] := by
  have h := l1_last
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [l1P, hl, List.dropLast_concat]

/-- The records loop's loads: record `c`, the claims' pointers' records, the claims' values. -/
def l1Ptrs : List (V × ℕ × ℕ) := [(.n 8, 0, 4), (.n 10, 0, 1), (.n 11, 23, 24), (.n 12, 0, 1), (.n 13, 23, 24)]

/-- The atoms giving the records loop's pointers, its guard and its next counter. -/
def l1Atoms : List Atom :=
  [.mul (.n 7) (.n 0) (.n 0), .mul (.n 8) (.n 2) (.n 7), .mul (.n 10) (.n 3) (.n 0), .load (.n 11) (.n 10) 0,
    .mul (.n 12) (.n 4) (.n 0), .load (.n 13) (.n 12) 0, .const (.n 22) (word 2 0), .mul (.n 23) (.n 0) (.n 22),
    .add (.n 24) (.n 23) (.n 1), .const (.n 25) (word 2 0), .mul (.n 26) (.n 0) (.n 25)]

theorem l1_static : l1P.all Stmt.straight = true ∧
    l1P.filterMap Stmt.callS =
      [(some (.n 24), fn_idx% «aggregate_claims_loop1», [.n 26, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], [])] ∧
    (fn% «aggregate_claims_loop1»).params = (List.range 7).map V.n ∧
    l1P.all (readsRng (fun _ => false) l1Ptrs) = true ∧ l1Atoms.all (fun a => atomIn a l1P) = true := by
  decide +kernel

/-- **An iteration of the records loop**, at the counter `g^c` on the records at `g^bCh`, the claims' pointers' at
`g^bF`, `g^bC`: its reads in `X` when the words it reads are; its callee the next iteration's tree, a phantom after
the last. -/
theorem l1_step {m bCh bF aF bC aC c : ℕ} (hc : c < m) (hm : m < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hXr : ∀ k < 4, X (bCh + 2 * c + k)) (hXf : X (bF + c)) (hXF : X (aF + 24 * c + 23)) (hXc : X (bC + c))
    (hXC : X (aC + 24 * c + 23)) {lsq lam : E} {rd : Reader}
    (hF : LoadHolds rd (gen ^ (bF + c)) 0 (gen ^ (aF + 24 * c)))
    (hC : LoadHolds rd (gen ^ (bC + c)) 0 (gen ^ (aC + 24 * c))) {σ : Val} {bufs : List ℕ}
    {kids : List Memory.Tree} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «aggregate_claims_loop1» σ bufs kids).Valid coreProgram rd
      [gen ^ c, gen ^ m, gen ^ bCh, gen ^ bF, gen ^ bC, lsq, lam] rets) :
    (∀ e ∈ (Memory.Tree.node fn_idx% «aggregate_claims_loop1» σ bufs kids).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «aggregate_claims_loop1») σ, ∃ i, A = addressOfIndex i ∧ X i) ∧
    ∃ k, kids = [k] ∧ k.name = fn_idx% «aggregate_claims_loop1» ∧ (c + 1 = m → ∃ f σ', k = .phantom f σ') ∧
      (c + 1 < m → k.Valid coreProgram rd [gen ^ (c + 1), gen ^ m, gen ^ bCh, gen ^ bF, gen ^ bC, lsq, lam] []) := by
  obtain ⟨st, cl, par, rg, ai⟩ := l1_static
  obtain ⟨hp, hev, hat, k, rfl, hkn, hk0, hk1⟩ := loop_parts find_l1 l1_body_eq st cl hv
  rw [par] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
  have hat' : ∀ a ∈ l1Atoms, a.Holds rd σ := fun a ha => hat a (atomIn_sound (List.all_eq_true.mp ai a ha))
  simp only [l1Atoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat'
  obtain ⟨e7, e8, e10, l11, e12, l13, c22, e23, e24, c25, e26⟩ := hat'
  have v8 : σ (.n 8) = gen ^ (bCh + 2 * c) := by
    rw [e8, e7, p2, p0, ← pow_add, ← pow_add]; congr 1; omega
  have v10 : σ (.n 10) = gen ^ (bF + c) := by rw [e10, p3, p0, ← pow_add]
  have v12 : σ (.n 12) = gen ^ (bC + c) := by rw [e12, p4, p0, ← pow_add]
  have v11 : σ (.n 11) = gen ^ (aF + 24 * c) := by rw [v10] at l11; exact loadHolds_eq l11 hF
  have v13 : σ (.n 13) = gen ^ (aC + 24 * c) := by rw [v12] at l13; exact loadHolds_eq l13 hC
  have hg : σ (.n 24) = gen ^ c * gen + gen ^ m := by rw [e24, e23, c22, word_gen, p0, p1]
  have hnx : σ (.n 26) = gen ^ (c + 1) := by rw [e26, c25, word_gen, p0, pow_succ]
  refine ⟨?_, k, rfl, hkn, fun hl => hk0 (by rw [hg]; exact (guard_eq_zero hc hm).mpr hl), fun hl => ?_⟩
  · rw [hev, funext aggKinds_guest.l1]
    refine plain_rng rg fun q hq k h1 h2 => ?_
    simp only [l1Ptrs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 ⊢
    · exact rng_gpow v8 (fun k _ h2 => hXr k h2) k h1 h2
    · exact rng_gpow v10 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXf) k h1 h2
    · exact rng_gpow v11 (fun k h1 h2 => by rw [show k = 23 by omega]; exact hXF) k h1 h2
    · exact rng_gpow v12 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXc) k h1 h2
    · exact rng_gpow v13 (fun k h1 h2 => by rw [show k = 23 by omega]; exact hXC) k h1 h2
  · have := hk1 (by rw [hg, Ne, guard_eq_zero hc hm]; omega)
    simp only [List.map_cons, List.map_nil] at this
    rwa [hnx, p1, p2, p3, p4, p5, p6] at this

/-- **The records loop from iteration `c` on** reads in `X` when the words it reads through its pointers are, the
records holding the claims' pointers. -/
theorem l1_plain {m bCh bF aF bC aC : ℕ} (hm : m < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hXr : ∀ c < m, ∀ k < 4, X (bCh + 2 * c + k)) (hXf : ∀ c < m, X (bF + c))
    (hXF : ∀ c < m, X (aF + 24 * c + 23)) (hXc : ∀ c < m, X (bC + c)) (hXC : ∀ c < m, X (aC + 24 * c + 23))
    {lsq lam : E} {rd : Reader}
    (hF : ∀ c < m, LoadHolds rd (gen ^ (bF + c)) 0 (gen ^ (aF + 24 * c)))
    (hC : ∀ c < m, LoadHolds rd (gen ^ (bC + c)) 0 (gen ^ (aC + 24 * c))) :
    ∀ c (t : Memory.Tree) {rets : List E}, c < m → t.name = fn_idx% «aggregate_claims_loop1» →
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ bCh, gen ^ bF, gen ^ bC, lsq, lam] rets →
      t.PlainAt coreProgram guestTk X := by
  intro c t rets hc hn hv
  refine loop_up (m := m) (Vt := fun c t => t.name = fn_idx% «aggregate_claims_loop1» ∧ ∃ rets,
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ bCh, gen ^ bF, gen ^ bC, lsq, lam] rets)
    (Q := fun _ t => t.PlainAt coreProgram guestTk X) ?_ (m - c - 1) c t (by omega) ⟨hn, rets, hv⟩
  intro c t hc ⟨hn, rets, hv⟩ ih
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  simp only [Tree.name] at hn
  subst hn
  obtain ⟨hown, k, rfl, hkn, hk0, hk1⟩ := l1_step hc hm (hXr c hc) (hXf c hc) (hXF c hc) (hXc c hc) (hXC c hc)
    (hF c hc) (hC c hc) hv
  refine plainAt_node hown fun k' hk => ?_
  rw [List.mem_singleton] at hk
  subst hk
  by_cases hl : c + 1 = m
  · obtain ⟨g, σ', rfl⟩ := hk0 hl
    exact plainAt_phantom
  · exact ih k' (by omega) ⟨hkn, [], hk1 (by omega)⟩

/-! ## The weights loop -/

theorem find_l2 : coreProgram.find? fn_idx% «aggregate_claims_loop2» = some fn% «aggregate_claims_loop2» :=
  coreProgram_find?_at (j := idx% «aggregate_claims_loop2») rfl

/-- `aggregate_claims_loop2`'s body but its return. -/
noncomputable def l2P : List Stmt := (fn% «aggregate_claims_loop2»).body.dropLast

theorem l2_last : (fn% «aggregate_claims_loop2»).body.getLast? = some (.ret []) := by kernel_rfl

theorem l2_body_eq : (fn% «aggregate_claims_loop2»).body = l2P ++ [.ret []] := by
  have h := l2_last
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [l2P, hl, List.dropLast_concat]

/-- The weights loop's loads: the point plus one, the claims' pointers' records, the claims, record `c`, the weights
`c` and `c + 1`. -/
def l2Ptrs : List (V × ℕ × ℕ) :=
  [(.n 4, 0, 23), (.n 8, 0, 1), (.n 9, 0, 23), (.n 10, 0, 1), (.n 11, 0, 23), (.n 172, 0, 1), (.n 173, 0, 1),
    (.n 180, 1, 2)]

/-- The atoms giving the weights loop's pointers, its guard and its next counter. -/
def l2Atoms : List Atom :=
  [.mul (.n 8) (.n 2) (.n 0), .load (.n 9) (.n 8) 0, .mul (.n 10) (.n 3) (.n 0), .load (.n 11) (.n 10) 0,
    .mul (.n 171) (.n 0) (.n 0), .mul (.n 172) (.n 5) (.n 171), .mul (.n 173) (.n 6) (.n 0),
    .mul (.n 180) (.n 6) (.n 0), .const (.n 181) (word 2 0), .mul (.n 182) (.n 0) (.n 181),
    .add (.n 183) (.n 182) (.n 1), .const (.n 184) (word 2 0), .mul (.n 185) (.n 0) (.n 184)]

theorem l2_static : l2P.all Stmt.straight = true ∧
    l2P.filterMap Stmt.callS =
      [(some (.n 183), fn_idx% «aggregate_claims_loop2», [.n 185, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7], [])] ∧
    (fn% «aggregate_claims_loop2»).params = (List.range 8).map V.n ∧
    l2P.all (readsRng (fun _ => false) l2Ptrs) = true ∧ l2Atoms.all (fun a => atomIn a l2P) = true := by
  decide +kernel

/-- **An iteration of the weights loop**, at the counter `g^c` on the claims' pointers' records at `g^bF`, `g^bC`,
the point plus one at `g^bP1`, the records at `g^bCh`, the weights at `g^bW`: its reads in `X` when the words it
reads are; its callee the next iteration's tree, a phantom after the last. -/
theorem l2_step {m bF aF bC aC bP1 bCh bW c : ℕ} (hc : c < m) (hm : m < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hXp : ∀ k < 23, X (bP1 + k)) (hXf : X (bF + c)) (hXF : ∀ k < 23, X (aF + 24 * c + k)) (hXc : X (bC + c))
    (hXC : ∀ k < 23, X (aC + 24 * c + k)) (hXr : X (bCh + 2 * c)) (hXw : X (bW + c)) (hXw1 : X (bW + c + 1))
    {lam : E} {rd : Reader}
    (hF : LoadHolds rd (gen ^ (bF + c)) 0 (gen ^ (aF + 24 * c)))
    (hC : LoadHolds rd (gen ^ (bC + c)) 0 (gen ^ (aC + 24 * c))) {σ : Val} {bufs : List ℕ}
    {kids : List Memory.Tree} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «aggregate_claims_loop2» σ bufs kids).Valid coreProgram rd
      [gen ^ c, gen ^ m, gen ^ bF, gen ^ bC, gen ^ bP1, gen ^ bCh, gen ^ bW, lam] rets) :
    (∀ e ∈ (Memory.Tree.node fn_idx% «aggregate_claims_loop2» σ bufs kids).events coreProgram,
      ∀ A ∈ e.plainAddrs (guestTk fn_idx% «aggregate_claims_loop2») σ, ∃ i, A = addressOfIndex i ∧ X i) ∧
    ∃ k, kids = [k] ∧ k.name = fn_idx% «aggregate_claims_loop2» ∧ (c + 1 = m → ∃ f σ', k = .phantom f σ') ∧
      (c + 1 < m → k.Valid coreProgram rd
        [gen ^ (c + 1), gen ^ m, gen ^ bF, gen ^ bC, gen ^ bP1, gen ^ bCh, gen ^ bW, lam] []) := by
  obtain ⟨st, cl, par, rg, ai⟩ := l2_static
  obtain ⟨hp, hev, hat, k, rfl, hkn, hk0, hk1⟩ := loop_parts find_l2 l2_body_eq st cl hv
  rw [par] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hp
  have hat' : ∀ a ∈ l2Atoms, a.Holds rd σ := fun a ha => hat a (atomIn_sound (List.all_eq_true.mp ai a ha))
  simp only [l2Atoms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Atom.Holds] at hat'
  obtain ⟨e8, l9, e10, l11, e171, e172, e173, e180, c181, e182, e183, c184, e185⟩ := hat'
  have v8 : σ (.n 8) = gen ^ (bF + c) := by rw [e8, p2, p0, ← pow_add]
  have v10 : σ (.n 10) = gen ^ (bC + c) := by rw [e10, p3, p0, ← pow_add]
  have v9 : σ (.n 9) = gen ^ (aF + 24 * c) := by rw [v8] at l9; exact loadHolds_eq l9 hF
  have v11 : σ (.n 11) = gen ^ (aC + 24 * c) := by rw [v10] at l11; exact loadHolds_eq l11 hC
  have v172 : σ (.n 172) = gen ^ (bCh + 2 * c) := by
    rw [e172, e171, p5, p0, ← pow_add, ← pow_add, show c + c = 2 * c by omega]
  have v173 : σ (.n 173) = gen ^ (bW + c) := by rw [e173, p6, p0, ← pow_add]
  have v180 : σ (.n 180) = gen ^ (bW + c) := by rw [e180, p6, p0, ← pow_add]
  have hg : σ (.n 183) = gen ^ c * gen + gen ^ m := by rw [e183, e182, c181, word_gen, p0, p1]
  have hnx : σ (.n 185) = gen ^ (c + 1) := by rw [e185, c184, word_gen, p0, pow_succ]
  refine ⟨?_, k, rfl, hkn, fun hl => hk0 (by rw [hg]; exact (guard_eq_zero hc hm).mpr hl), fun hl => ?_⟩
  · rw [hev, funext aggKinds_guest.l2]
    refine plain_rng rg fun q hq k h1 h2 => ?_
    simp only [l2Ptrs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 ⊢
    · exact rng_gpow p4 (fun k _ h2 => hXp k h2) k h1 h2
    · exact rng_gpow v8 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXf) k h1 h2
    · exact rng_gpow v9 (fun k _ h2 => hXF k h2) k h1 h2
    · exact rng_gpow v10 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXc) k h1 h2
    · exact rng_gpow v11 (fun k _ h2 => hXC k h2) k h1 h2
    · exact rng_gpow v172 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXr) k h1 h2
    · exact rng_gpow v173 (fun k _ h2 => by rw [show k = 0 by omega, Nat.add_zero]; exact hXw) k h1 h2
    · exact rng_gpow v180 (fun k h1 h2 => by rw [show k = 1 by omega]; exact hXw1) k h1 h2
  · have := hk1 (by rw [hg, Ne, guard_eq_zero hc hm]; omega)
    simp only [List.map_cons, List.map_nil] at this
    rwa [hnx, p1, p2, p3, p4, p5, p6, p7] at this

/-- **The weights loop from iteration `c` on** reads in `X` when the words it reads through its pointers are, the
records holding the claims' pointers. -/
theorem l2_plain {m bF aF bC aC bP1 bCh bW : ℕ} (hm : m < 2 ^ 64 - 1) {X : ℕ → Prop}
    (hXp : ∀ k < 23, X (bP1 + k)) (hXf : ∀ c < m, X (bF + c)) (hXF : ∀ c < m, ∀ k < 23, X (aF + 24 * c + k))
    (hXc : ∀ c < m, X (bC + c)) (hXC : ∀ c < m, ∀ k < 23, X (aC + 24 * c + k)) (hXr : ∀ c < m, X (bCh + 2 * c))
    (hXw : ∀ c ≤ m, X (bW + c)) {lam : E} {rd : Reader}
    (hF : ∀ c < m, LoadHolds rd (gen ^ (bF + c)) 0 (gen ^ (aF + 24 * c)))
    (hC : ∀ c < m, LoadHolds rd (gen ^ (bC + c)) 0 (gen ^ (aC + 24 * c))) :
    ∀ c (t : Memory.Tree) {rets : List E}, c < m → t.name = fn_idx% «aggregate_claims_loop2» →
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ bF, gen ^ bC, gen ^ bP1, gen ^ bCh, gen ^ bW, lam] rets →
      t.PlainAt coreProgram guestTk X := by
  intro c t rets hc hn hv
  refine loop_up (m := m) (Vt := fun c t => t.name = fn_idx% «aggregate_claims_loop2» ∧ ∃ rets,
      t.Valid coreProgram rd [gen ^ c, gen ^ m, gen ^ bF, gen ^ bC, gen ^ bP1, gen ^ bCh, gen ^ bW, lam] rets)
    (Q := fun _ t => t.PlainAt coreProgram guestTk X) ?_ (m - c - 1) c t (by omega) ⟨hn, rets, hv⟩
  intro c t hc ⟨hn, rets, hv⟩ ih
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  simp only [Tree.name] at hn
  subst hn
  obtain ⟨hown, k, rfl, hkn, hk0, hk1⟩ := l2_step hc hm hXp (hXf c hc) (hXF c hc) (hXc c hc) (hXC c hc)
    (hXr c hc) (hXw c hc.le) (by rw [Nat.add_assoc]; exact hXw (c + 1) hc) (hF c hc) (hC c hc) hv
  refine plainAt_node hown fun k' hk => ?_
  rw [List.mem_singleton] at hk
  subst hk
  by_cases hl : c + 1 = m
  · obtain ⟨g, σ', rfl⟩ := hk0 hl
    exact plainAt_phantom
  · exact ih k' (by omega) ⟨hkn, [], hk1 (by omega)⟩

/-! ## The sumcheck -/

/-- The sumcheck's loads: its messages, its point. -/
def bsPtrs : List (V × ℕ × ℕ) := [(.n 1, 0, 46), (.n 3, 0, 23)]

theorem bs_plStatic : bsBody.filterMap Stmt.callS = [] ∧ bsBody.all (readsRng (tkIn bsToks) bsPtrs) = true := by
  decide +kernel

/-- **The sumcheck reads in `X`** when its messages from `g^bM` and its point at `g^bP` are. -/
theorem bs_plainAt {bM bP : ℕ} {X : ℕ → Prop} (hXm : ∀ k < 46, X (bM + k)) (hXp : ∀ k < 23, X (bP + k))
    {rd : Reader} {t : Memory.Tree} {a0 a2 a4 : E} {rets : List E} (hn : t.name = fn_idx% «batch_sumcheck__L23»)
    (hv : t.Valid coreProgram rd [a0, gen ^ bM, a2, gen ^ bP, a4] rets) : t.PlainAt coreProgram guestTk X := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
  simp only [Tree.name] at hn
  subst hn
  obtain ⟨fn, hf, hp, es, vs, hw, -, -, hk⟩ := hv
  rw [find_bs, Option.some.injEq] at hf
  subst hf
  rw [bs_params] at hp
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, p1, -, p3, -⟩ := hp
  have hs : bsBody.all Stmt.straight = true := bs_kstatic.1
  have hw' : walk σ (fn% «batch_sumcheck__L23»).body = .ret (bsBody.flatMap (slEvs σ)) [.n 376, .n 377] := by
    rw [bs_body_eq]; exact walk_straight σ _ bsBody hs
  obtain ⟨cl, rg⟩ := bs_plStatic
  rw [hw', Out.ret.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rw [(straight_parts σ _ hs).2.2.2, cl] at hk
  obtain rfl : kids = [] := by
    cases kids with
    | nil => rfl
    | cons _ _ => exact hk.elim
  refine plainAt_node ?_ fun k hk => (List.not_mem_nil hk).elim
  rw [Memory.events_node find_bs hw', funext aggKinds_guest.bs]
  refine plain_rng rg fun q hq k h1 h2 => ?_
  simp only [bsPtrs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only at h1 h2 ⊢
  · exact rng_gpow p1 (fun k _ h2 => hXm k h2) k h1 h2
  · exact rng_gpow p3 (fun k _ h2 => hXp k h2) k h1 h2

end
end LeanVM.Guest.B1.Main

/-
  LeanVM.Guest.B1.Terminal.TermKids

  `check_opening_terminal`'s callees on the honest words: the prefix chains, the public input's
  chain, the selector tables, the column selectors, the outputs' chain, the ring switch's weight,
  each complete, placed.
-/

module

public import LeanVM.Guest.B1.Terminal.PiChain
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«check_opening_terminal_loop0»
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Terminal.SelComplete
public import LeanVM.Guest.B1.Terminal.KidsDep
public import LeanVM.Guest.B1.Terminal.EqPrefixIn
public import LeanVM.Guest.B1.Ring.WeightComplete
public import LeanVM.Guest.B1.Terminal.Holds
import LeanVM.KernelRfl

/-!
## `check_opening_terminal_loop0`, completely: over the public input's honest chain, the loop runs  from `g^k` to its end `g^m`, loading only the chain and the point.
-/

/-!
# `check_opening_terminal_loop0`, completely

The honest memory: the chain `cs` (`m + 1` words) at `g^bc` and the point `ps` (`m` words) at
`g^bp`, each step `cs[k+1] = cs[k]·ps[k]`, `1 ≤ k < m`. `l15_iter`: at `g^k`, `1 ≤ k < m`, the
evident valuation walks the body, its loads in the chain's and the point's regions, its call the
next iteration's. `l15_relIn`: the loop's relation from every `g^k`, `1 ≤ k < m`, by a tree
loading only those regions.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- `check_opening_terminal_loop0`'s statements before its `ret`. -/
def l15Pre : List Stmt :=
  [.atom (.mul (.n (val% «check_opening_terminal_loop0» "s0#0")) (.n (val% «check_opening_terminal_loop0» "pi_chain")) (.n (val% «check_opening_terminal_loop0» "xk"))), .atom (.load (.n (val% «check_opening_terminal_loop0» "s0#1")) (.n (val% «check_opening_terminal_loop0» "s0#0")) 0),
    .atom (.mul (.n (val% «check_opening_terminal_loop0» "s0#2")) (.n (val% «check_opening_terminal_loop0» "point1")) (.n (val% «check_opening_terminal_loop0» "xk"))), .atom (.load (.n (val% «check_opening_terminal_loop0» "s0#3")) (.n (val% «check_opening_terminal_loop0» "s0#2")) 0),
    .atom (.mul (.n (val% «check_opening_terminal_loop0» "s0#4")) (.n (val% «check_opening_terminal_loop0» "s0#1")) (.n (val% «check_opening_terminal_loop0» "s0#3"))), .atom (.mul (.n (val% «check_opening_terminal_loop0» "s0#5")) (.n (val% «check_opening_terminal_loop0» "pi_chain")) (.n (val% «check_opening_terminal_loop0» "xk"))),
    .atom (.load (.n (val% «check_opening_terminal_loop0» "s0#4")) (.n (val% «check_opening_terminal_loop0» "s0#5")) 1), .atom (.const (.n (val% «check_opening_terminal_loop0» "s2#0")) (word 2 0)),
    .atom (.mul (.n (val% «check_opening_terminal_loop0» "s2#1")) (.n (val% «check_opening_terminal_loop0» "xk")) (.n (val% «check_opening_terminal_loop0» "s2#0"))), .atom (.add (.n (val% «check_opening_terminal_loop0» "s2#2")) (.n (val% «check_opening_terminal_loop0» "s2#1")) (.n (val% «check_opening_terminal_loop0» "bound"))),
    .atom (.const (.n (val% «check_opening_terminal_loop0» "s2#3")) (word 2 0)), .atom (.mul (.n (val% «check_opening_terminal_loop0» "s2#4")) (.n (val% «check_opening_terminal_loop0» "xk")) (.n (val% «check_opening_terminal_loop0» "s2#3"))),
    .callIf (.n (val% «check_opening_terminal_loop0» "s2#2")) fn_idx% «check_opening_terminal_loop0» [.n (val% «check_opening_terminal_loop0» "s2#4"), .n (val% «check_opening_terminal_loop0» "bound"), .n (val% «check_opening_terminal_loop0» "pi_chain"), .n (val% «check_opening_terminal_loop0» "point1")]]

theorem find_loop15 : coreProgram.find? fn_idx% «check_opening_terminal_loop0» = some
    fn% «check_opening_terminal_loop0» :=
  coreProgram_find?_at (j := idx% «check_opening_terminal_loop0») rfl

theorem l15_body : Fn.body fn% «check_opening_terminal_loop0» = l15Pre ⧺ [.ret []] := by
  obtain ⟨fn, hf, -, hb⟩ := loop15Found
  rw [find_loop15, Option.some.injEq] at hf
  subst hf
  rw [hb]; rfl

theorem l15_straight : l15Pre.all Main.Stmt.straight = true := by decide +kernel

theorem l15_loads : l15Pre.filterMap Stmt.loadS = [(.n (val% «check_opening_terminal_loop0» "s0#0"), 0), (.n (val% «check_opening_terminal_loop0» "s0#2"), 0), (.n (val% «check_opening_terminal_loop0» "s0#5"), 1)] := by
  decide +kernel

theorem l15_callS : l15Pre.filterMap Main.Stmt.callS =
    [(some (.n (val% «check_opening_terminal_loop0» "s2#2")), fn_idx% «check_opening_terminal_loop0», [.n (val% «check_opening_terminal_loop0» "s2#4"), .n (val% «check_opening_terminal_loop0» "bound"), .n (val% «check_opening_terminal_loop0» "pi_chain"), .n (val% «check_opening_terminal_loop0» "point1")],
        [])] := by decide +kernel

/-- `check_opening_terminal_loop0`'s evident valuation at `x`, the chain's word `a` and the point's
`b`. -/
noncomputable def l15σ (x N ch p a b : E) : Val :=
  B1.Val.ofArgs [x, N, ch, p, ch * x, a, p * x, b, a * b, ch * x, word 2 0, x * word 2 0,
    x * word 2 0 + N, word 2 0, x * word 2 0]

theorem l15_addr (b c k : ℕ) : (ofK (addressOfIndex b) * gen ^ c).limb 0 * addressOfIndex k =
    addressOfIndex (b + c + k) := by
  have e : ofK (addressOfIndex b) * gen ^ c = ofK (addressOfIndex (b + c)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, pow_add]
  rw [e, Main.addr_ofK]

/-- **One iteration of `check_opening_terminal_loop0`, loading the chain and the point.** -/
theorem l15_iter {rd : Reader} {bc bp m : ℕ} {cs ps : List E} (hcl : cs.length = m + 1)
    (hpl : ps.length = m) (hc : ReadsAt rd (ofK (addressOfIndex bc)) cs) (hp : ReadsAt rd (ofK
        (addressOfIndex bp)) ps)
    (hstep : ∀ k, 1 ≤ k → k < m → cs.getD (k + 1) 0 = cs.getD k 0 * ps.getD k 0) {R : ℕ → Prop}
    (hR : ∀ i, (bc ≤ i ∧ i ≤ bc + m) ∨ (bp ≤ i ∧ i < bp + m) → R i) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k < m)
    (hnext : k + 1 < m → coreProgram.RelIn rd R fn_idx% «check_opening_terminal_loop0»
      [gen ^ (k + 1), gen ^ m, ofK (addressOfIndex bc), ofK (addressOfIndex bp)] []) :
    coreProgram.RelIn rd R fn_idx% «check_opening_terminal_loop0» [gen ^ k, gen ^ m,
        ofK (addressOfIndex bc), ofK
        (addressOfIndex bp)] [] := by
  set σ := l15σ (gen ^ k) (gen ^ m) (ofK (addressOfIndex bc)) (ofK (addressOfIndex bp)) (cs.getD k
      0) (ps.getD k 0)
    with hσ
  have hw := Main.walk_straight σ [] l15Pre l15_straight
  rw [← l15_body] at hw
  have lc : ∀ j (hj : j ≤ m), LoadHolds rd (ofK (addressOfIndex bc)) j (cs.getD j 0) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hc j (by omega)
  have lp : LoadHolds rd (ofK (addressOfIndex bp)) k (ps.getD k 0) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hp k (by omega)
  have hw2 : word 2 0 = gen := word_gen
  refine relIn_of_walk coreProgram_wf find_loop15 rfl hw rfl ?_ ?_ ?_
  · intro e he
    obtain ⟨st, hst, he⟩ := List.mem_flatMap.mp he
    simp only [l15Pre, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he
    all_goals try (subst he)
    · rfl
    · show LoadHolds rd (ofK (addressOfIndex bc) * gen ^ k) 0 (cs.getD k 0)
      rw [loadHolds_mul_gen_pow]; exact lc k (by omega)
    · rfl
    · show LoadHolds rd (ofK (addressOfIndex bp) * gen ^ k) 0 (ps.getD k 0)
      rw [loadHolds_mul_gen_pow]; exact lp
    · rfl
    · rfl
    · show LoadHolds rd (ofK (addressOfIndex bc) * gen ^ k) 1 (cs.getD k 0 * ps.getD k 0)
      rw [loadHolds_mul_gen_pow, ← hstep k hk1 hkm]; exact lc (k + 1) (by omega)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases he with rfl | he
      · show IsInK (gen ^ k * word 2 0 + gen ^ m)
        rw [hw2]
        exact isInK_add (isInK_mul (gen_pow_isInK k) (by simpa using gen_pow_isInK 1))
          (gen_pow_isInK m)
      · split at he <;> subst he <;> trivial
  · intro A hA
    rw [loadAddrs_straight σ l15Pre l15_straight, l15_loads] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl
    · refine ⟨bc + k + 0, l15_addr bc k 0, hR _ (Or.inl ⟨by omega, by omega⟩)⟩
    · refine ⟨bp + k + 0, l15_addr bp k 0, hR _ (Or.inr ⟨by omega, by omega⟩)⟩
    · refine ⟨bc + k + 1, l15_addr bc k 1, hR _ (Or.inl ⟨by omega, by omega⟩)⟩
  · intro c hc htaken
    rw [(Main.straight_parts σ l15Pre l15_straight).2.2.2, l15_callS] at hc
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    simp only [Main.mkCall, decide_eq_true_eq] at htaken ⊢
    have hk' : k + 1 < m := by
      by_contra hc'
      have : k + 1 = m := by omega
      subst this
      apply htaken
      show gen ^ k * word 2 0 + gen ^ (k + 1) = 0
      rw [hw2, gen_pow_mul_gen]; exact e_add_self _
    show coreProgram.RelIn rd R fn_idx% «check_opening_terminal_loop0»
      [gen ^ k * word 2 0, gen ^ m, ofK (addressOfIndex bc), ofK (addressOfIndex bp)] []
    rw [hw2, gen_pow_mul_gen]
    exact hnext hk'

/-- **`check_opening_terminal_loop0`, completely, loading the chain and the point**: from every
`g^k`, `1 ≤ k < m`. -/
theorem l15_relIn {rd : Reader} {bc bp m : ℕ} {cs ps : List E} (hcl : cs.length = m + 1)
    (hpl : ps.length = m) (hc : ReadsAt rd (ofK (addressOfIndex bc)) cs) (hp : ReadsAt rd (ofK
        (addressOfIndex bp)) ps)
    (hstep : ∀ k, 1 ≤ k → k < m → cs.getD (k + 1) 0 = cs.getD k 0 * ps.getD k 0) {R : ℕ → Prop}
    (hR : ∀ i, (bc ≤ i ∧ i ≤ bc + m) ∨ (bp ≤ i ∧ i < bp + m) → R i) :
    ∀ t k, k + 1 + t = m → 1 ≤ k →
      coreProgram.RelIn rd R fn_idx% «check_opening_terminal_loop0» [gen ^ k, gen ^ m,
          ofK (addressOfIndex bc), ofK
          (addressOfIndex bp)] [] := by
  intro t
  induction t with
  | zero =>
    exact fun k hk hk1 ↦ l15_iter hcl hpl hc hp hstep hR hk1 (by omega) fun h ↦ absurd h (by omega)
  | succ t ih =>
    exact fun k hk hk1 ↦ l15_iter hcl hpl hc hp hstep hR hk1 (by omega)
      fun _ ↦ ih (k + 1) (by omega) (by omega)

end
end LeanVM.Guest.B1.VerifySub

/-!
# The terminal's callees

The caller's words: `TermBases` names the bases of the pointer arguments (`termArgs`), `TermRegion`
the words the terminal and its callees read there. `TermData` gathers the honest data: the bus
point `zs`, the tables' point `chis`, the outputs' point, the ring switch's point and
coefficients, the terminal point `x`, the committed columns' logs `KC` and offsets `OF`, the memory's
log `m` and `KECCAK`'s `τ`.

The honest buffers: `eqChain s as bs`, the prefix products `eq_prefix_chain` writes from the seed
`s`; `piW`, the public input's chain. `termKids`: the 101 callees in order, each column selector reading the selector
tables' result (`selKid`); the last the out-of-domain claim's chain, seeded with the next power of `λ`; each is complete,
placed, within its bound (`termKids_completeB`, `Terminal/TermCompleteB`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)
open Finset

@[expose] public section

/-! ## The caller's words -/

/-- The bases of `check_opening_terminal`'s pointer arguments. -/
structure TermBases where
  gsq : ℕ
  zeta : ℕ
  chi : ℕ
  kb : ℕ
  off : ℕ
  zv : ℕ
  ct : ℕ
  pt : ℕ
  pt1 : ℕ
  oz : ℕ

/-- `check_opening_terminal`'s arguments, its pointers at their bases. -/
def termArgs (B : TermBases) (rm gmu gzcn glm gtau lamCl inner yr target gm : E) : List E :=
  [ofK (addressOfIndex B.gsq), ofK (addressOfIndex B.zeta), ofK (addressOfIndex B.chi), rm, gmu,
    gzcn, glm, gtau, ofK (addressOfIndex B.kb), lamCl, ofK (addressOfIndex B.off),
    ofK (addressOfIndex B.zv), ofK (addressOfIndex B.ct), ofK (addressOfIndex B.pt),
    ofK (addressOfIndex B.pt1), inner, yr, target, ofK (addressOfIndex B.oz), gm]

/-- **The caller's words the terminal reads**: the bus point (`nz` words) and the tables' point
(`nc`), the base `kappa_base`, the columns' offsets, the selector's nibble shares at
`g_squares·g^34`, the outputs' point and the ring switch's (`τ + 6` words each, the latter at
`z_vals·g^39`), the ring map's coefficients, the terminal point and its complements, the
out-of-domain point (`nm` words). -/
def TermRegion (B : TermBases) (nz nc τ nm : ℕ) (i : ℕ) : Prop :=
  (B.zeta ≤ i ∧ i < B.zeta + nz) ∨ (B.chi ≤ i ∧ i < B.chi + nc) ∨
    (B.kb ≤ i ∧ i < B.kb + 8) ∨ (B.off ≤ i ∧ i < B.off + Tables.nCommittedCols) ∨
    (B.gsq + 34 ≤ i ∧ i < B.gsq + 34 + 128) ∨
    (B.zv ≤ i ∧ i < B.zv + (τ + 6)) ∨ (B.zv + 39 ≤ i ∧ i < B.zv + 39 + (τ + 6)) ∨
    (B.ct ≤ i ∧ i < B.ct + 64) ∨ (B.pt ≤ i ∧ i < B.pt + 40) ∨ (B.pt1 ≤ i ∧ i < B.pt1 + 40) ∨
    (B.oz ≤ i ∧ i < B.oz + nm)

/-- A goal `TermRegion … i`, one range at a time by `omega` (on the whole disjunction `omega` splits on every
range). -/
macro "term_region" : tactic => `(tactic| (unfold TermRegion; first
  | (left; exact ⟨by omega, by omega⟩)
  | (iterate 1 right); left; exact ⟨by omega, by omega⟩
  | (iterate 2 right); left; exact ⟨by omega, by omega⟩
  | (iterate 3 right); left; exact ⟨by omega, by omega⟩
  | (iterate 4 right); left; exact ⟨by omega, by omega⟩
  | (iterate 5 right); left; exact ⟨by omega, by omega⟩
  | (iterate 6 right); left; exact ⟨by omega, by omega⟩
  | (iterate 7 right); left; exact ⟨by omega, by omega⟩
  | (iterate 8 right); left; exact ⟨by omega, by omega⟩
  | (iterate 9 right); left; exact ⟨by omega, by omega⟩
  | (iterate 10 right); exact ⟨by omega, by omega⟩
  | omega))

/-- The honest data the terminal's callees use. -/
structure TermData where
  B : TermBases
  rm : E
  gmu : E
  gzcn : E
  glm : E
  gtau : E
  zs : List E
  chis : List E
  outPt : List E
  ringPoint : List E
  coeffs : List E
  x : List E
  ood : List E
  gm : E
  sO : E
  KC : List ℕ
  OF : List ℕ
  m : ℕ
  τ : ℕ

/-! ## The honest buffers -/

/-- `1 + x`, zero-padded: the words at `point1`. -/
def p1Of (x : List E) : List E := (padPoint x).map (1 + ·)

/-- The selector tables' point. -/
def pt32 (x : List E) : List E := (padPoint x).take 32

/-- The selector tables' complements. -/
def pt132 (x : List E) : List E := (p1Of x).take 32

/-- The prefix products `eq_prefix_chain(chain, s, a, b1, g^|as|)` writes. -/
def eqChain (s : E) (as bs : List E) : List E := (List.range (as.length + 1)).map (prefixProd s as bs)

/-- The public input's chain: `1`, then `(rm + ps[0])·Π_{0 < i < k} ps[i]`, `1 ≤ k ≤ m`. -/
def piW (rm : E) (ps : List E) (m : ℕ) : List E :=
  (List.range (m + 1)).map fun k => if k = 0 then 1 else (rm + ps.getD 0 0) * ∏ i ∈ Ico 1 k, ps.getD i 0

theorem p1Of_length {x : List E} (h : x.length ≤ termPointCap) : (p1Of x).length = 40 := by
  simp [p1Of, padPoint_length h]

theorem eqChain_length (s : E) (as bs : List E) : (eqChain s as bs).length = as.length + 1 := by
  simp [eqChain]

theorem piW_length (rm : E) (ps : List E) (m : ℕ) : (piW rm ps m).length = m + 1 := by simp [piW]

theorem piW_getD {rm : E} {ps : List E} {m k : ℕ} (hk : k ≤ m) :
    (piW rm ps m).getD k 0 = if k = 0 then 1 else (rm + ps.getD 0 0) * ∏ i ∈ Ico 1 k, ps.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [piW]; omega)]
  simp [piW]

theorem ofK_gpow_mul_gen (b c : ℕ) : ofK (addressOfIndex b) * gen ^ c = ofK (addressOfIndex (b +
    c)) := by
  rw [gen_pow_eq_ofK, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, pow_add]

theorem regionL_cons {L : Main.Layout} (q : ℕ × List E) {i : ℕ} (h : RegionL L i) :
    RegionL (q :: L) i := by
  obtain ⟨q', hq, h⟩ := h
  exact ⟨q', List.mem_cons_of_mem _ hq, h⟩

theorem regionL_head {L : Main.Layout} {b : ℕ} {xs : List E} {i : ℕ} (h1 : b ≤ i)
    (h2 : i < b + xs.length) : RegionL ((b, xs) :: L) i :=
  ⟨(b, xs), List.mem_cons_self, h1, h2⟩

/-! ## The callees -/

/-- The value of committed column `c`'s selector: the eq weight of its offset's bits above its log
against the point's. -/
def selRet (x : List E) (KC OF : List ℕ) (c : ℕ) : E :=
  Tables.bitsEq ((List.range (32 - KC.getD c 0)).map fun i => (OF.getD c 0).testBit (KC.getD c 0 + i))
    ((pt32 x).drop (KC.getD c 0)) ((pt132 x).drop (KC.getD c 0))

/-- `selector_tables`' result among the results before. -/
def stRes (pv : List (List E × Main.Layout)) : List E × Main.Layout := pv.getD 3 ([], [])

/-- **Committed column `c`'s selector**, on `selector_tables`' result (entered when it is one). -/
noncomputable def selKid (D : TermData) (c : ℕ) : KidD := fun pv =>
  open Classical in
  ⟨Tables.lName columnSelectorS (D.KC.getD c 0),
    decide (Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) (stRes pv).1 (stRes pv).2),
    [gen ^ D.OF.getD c 0, (stRes pv).1.getD 0 0, ofK (addressOfIndex (D.B.gsq + 34))],
    if Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) (stRes pv).1 (stRes pv).2 then
      (stRes pv).2 ++ Tables.stLin D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) ++
        [(D.B.gsq + 34, gTabW)] else [],
    Returns [selRet D.x D.KC D.OF c]⟩

/-- **`check_opening_terminal`'s callees, in order**, its buffers from `b0`. -/
noncomputable def termKids (Lin : Main.Layout) (D : TermData) (b0 : ℕ) : List KidD :=
  [fun _ => ⟨fn_idx% «eq_prefix_chain», true,
      [ofK (addressOfIndex b0), word 1 0, ofK (addressOfIndex D.B.zeta), ofK (addressOfIndex
          D.B.pt1), D.gmu],
      (b0, eqChain (word 1 0) D.zs ((p1Of D.x).take D.zs.length)) :: Lin, Returns []⟩,
    fun _ => ⟨fn_idx% «eq_prefix_chain», true,
      [ofK (addressOfIndex (b0 + 35)), word 1 0, ofK (addressOfIndex D.B.chi), ofK (addressOfIndex
          D.B.pt1), D.gzcn],
      (b0 + 35, eqChain (word 1 0) D.chis ((p1Of D.x).take D.chis.length)) :: Lin, Returns []⟩,
    fun _ => ⟨fn_idx% «check_opening_terminal_loop0», decide (word 2 0 + D.glm ≠ 0),
      [word 2 0, D.glm, ofK (addressOfIndex (b0 + 70)), ofK (addressOfIndex D.B.pt1)],
      (b0 + 70, piW D.rm (p1Of D.x) D.m) :: Lin, Returns []⟩,
    fun _ => ⟨fn_idx% «selector_tables», true, [ofK (addressOfIndex D.B.pt), ofK (addressOfIndex D.B.pt1)],
      Tables.stLin D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x),
      Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x)⟩] ++
  (List.range Tables.nCommittedCols).map (selKid D) ++
  [fun _ => ⟨fn_idx% «eq_prefix_chain», true,
      [ofK (addressOfIndex (b0 + 105)), word 1 0, ofK (addressOfIndex D.B.zv), ofK (addressOfIndex D.B.pt1), D.gtau * word 64 0],
      (b0 + 105, eqChain (word 1 0) D.outPt ((p1Of D.x).take D.outPt.length)) :: Lin, Returns []⟩,
    fun _ => ⟨fn_idx% «ring_switch_weight», true,
      [ofK (addressOfIndex D.B.zv) * word 549755813888 0, ofK (addressOfIndex D.B.pt1), ofK
          (addressOfIndex D.B.ct),
        D.gtau * word 64 0],
      [(D.B.zv + 39, D.ringPoint), (D.B.pt1, (p1Of D.x).take (D.τ + 6)), (D.B.ct, D.coeffs)],
      Returns [ringWeight D.ringPoint (((p1Of D.x).take (D.τ + 6)).map (1 + ·)) D.coeffs]⟩,
    fun _ => ⟨fn_idx% «eq_prefix_chain», true,
      [ofK (addressOfIndex (b0 + 146)), D.sO, ofK (addressOfIndex D.B.oz), ofK (addressOfIndex D.B.pt1),
        D.gm],
      (b0 + 146, eqChain D.sO D.ood ((p1Of D.x).take D.ood.length)) :: Lin, Returns []⟩]

theorem termKids_length (Lin : Main.Layout) (D : TermData) (b0 : ℕ) :
    (termKids Lin D b0).length = 101 := by
  simp [termKids, Tables.nCommittedCols]

/-! ## Each callee, complete -/

theorem eqc_pure : coreProgram.PureIn (fn_idx% «eq_prefix_chain» :: eqPrefixRunNames) :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem l15_pure : coreProgram.PureIn [fn_idx% «check_opening_terminal_loop0»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem low_rc {κ : ℕ} (hκ : 6 ≤ κ) {rd : Reader} (hl : LowDef κ rd) {n : ℕ} (hn : n ≤ 40) :
    RangeChecked rd (gen ^ n) (gen ^ 40) := by
  have h40 : 40 < 2 ^ κ := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hκ)
  have l1 := hl n (by omega)
  have l2 := hl (40 - n) (by omega)
  have a : ∀ a, (gen ^ a).limb 0 * addressOfIndex 0 = addressOfIndex a := fun a => by
    rw [gen_pow_eq_ofK, Main.addr_ofK, Nat.add_zero]
  obtain ⟨t1, h1⟩ := Option.isSome_iff_exists.mp l1
  obtain ⟨t2, h2⟩ := Option.isSome_iff_exists.mp l2
  exact ⟨gen ^ (40 - n), t1, t2, ⟨gen_pow_isInK n, by rw [a]; exact h1⟩,
    by rw [← pow_add, Nat.add_sub_cancel' hn], ⟨gen_pow_isInK _, by rw [a]; exact h2⟩⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The callees' words -/

/-- The terminal's buffers' honest words. -/
def termOwn (D : TermData) : List (List E) :=
  [eqChain (word 1 0) D.zs ((p1Of D.x).take D.zs.length),
    eqChain (word 1 0) D.chis ((p1Of D.x).take D.chis.length), piW D.rm (p1Of D.x) D.m,
    eqChain (word 1 0) D.outPt ((p1Of D.x).take D.outPt.length),
    eqChain D.sO D.ood ((p1Of D.x).take D.ood.length)]

/-- The terminal's buffers, placed from `b0`. -/
def termBufs (D : TermData) (b0 : ℕ) : Main.Layout :=
  [(b0, eqChain (word 1 0) D.zs ((p1Of D.x).take D.zs.length)),
    (b0 + 35, eqChain (word 1 0) D.chis ((p1Of D.x).take D.chis.length)),
    (b0 + 70, piW D.rm (p1Of D.x) D.m),
    (b0 + 105, eqChain (word 1 0) D.outPt ((p1Of D.x).take D.outPt.length)),
    (b0 + 146, eqChain D.sO D.ood ((p1Of D.x).take D.ood.length))]

theorem termBuf_eq (D : TermData) (b0 : ℕ) : bufL b0 [35, 35, 35, 41, 31] (termOwn D) =
    termBufs D b0 := by
  simp [bufL, bases, termOwn, termBufs, Nat.add_assoc]

theorem kid_getD_mem {l : List KidD} {j : ℕ} (h : j < l.length) : l.getD j noKid ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem stRes_take (outs : List (List E × Main.Layout)) (j : ℕ) :
    stRes (outs.take j) = if 3 < j then stRes outs else ([], []) := by
  unfold stRes
  split
  · simp [List.getD_eq_getElem?_getD, *]
  · simp [List.getD_eq_getElem?_getD, *]

theorem stOut_nil {a b : ℕ} {p p1 : List E} : ¬ Tables.stOut a b p p1 [] [] := by
  rintro ⟨_, h, -⟩; simp at h

theorem selKid_taken {D : TermData} {c : ℕ} {outs : List (List E × Main.Layout)} {j : ℕ}
    (ht : (selKid D c (outs.take j)).taken = true) :
    3 < j ∧ stRes (outs.take j) = stRes outs ∧
      Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) (stRes outs).1 (stRes outs).2 := by
  have hst : Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) (stRes (outs.take j)).1
      (stRes (outs.take j)).2 := @of_decide_eq_true _ (Classical.propDecidable _) ht
  rw [stRes_take] at hst ⊢
  split at hst
  · rename_i h; exact ⟨h, by rw [ite_pos' h], hst⟩
  · exact absurd hst stOut_nil

theorem selKid_lin {D : TermData} {c : ℕ} {outs : List (List E × Main.Layout)} {j : ℕ}
    (ht : (selKid D c (outs.take j)).taken = true) :
    (selKid D c (outs.take j)).Lin =
      (stRes outs).2 ++ Tables.stLin D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) ++
        [(D.B.gsq + 34, gTabW)] := by
  obtain ⟨-, e, hst⟩ := selKid_taken ht
  show @ite _ _ (Classical.propDecidable _) _ _ = _
  rw [e, @ite_pos' _ _ (Classical.propDecidable _) _ _ hst]

theorem regionL_append {L L' : Main.Layout} {i : ℕ} (h : RegionL (L ++ L') i) :
    RegionL L i ∨ RegionL L' i := by
  obtain ⟨q, hq, h⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl ⟨q, hq, h⟩
  · exact Or.inr ⟨q, hq, h⟩

theorem regionL_cons_iff {q : ℕ × List E} {L : Main.Layout} {i : ℕ} (h : RegionL (q :: L) i) :
    (q.1 ≤ i ∧ i < q.1 + q.2.length) ∨ RegionL L i := by
  obtain ⟨q', hq, h⟩ := h
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inl h
  · exact Or.inr ⟨q', hq, h⟩

theorem termKid3 (Lin : Main.Layout) (D : TermData) (b0 : ℕ) (outs : List (List E × Main.Layout)) :
    kidAt (termKids Lin D b0) [] outs 3 = ⟨fn_idx% «selector_tables», true,
      [ofK (addressOfIndex D.B.pt), ofK (addressOfIndex D.B.pt1)], Tables.stLin D.B.pt D.B.pt1 (pt32
          D.x) (pt132 D.x),
      Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x)⟩ := rfl

/-- **The callees read the caller's words, the buffers and `selector_tables`' result.** -/
theorem termKids_regions (Lin : Main.Layout) (D : TermData) (b0 : ℕ)
    (hreg : ∀ i, TermRegion D.B D.zs.length D.chis.length D.τ D.ood.length i → RegionL Lin i)
    (hτ : D.τ + 6 ≤ 34) (hrl : D.ringPoint.length = D.τ + 6) (hcf : D.coeffs.length = 64)
    (hxl : D.x.length ≤ 32) (outs : List (List E × Main.Layout)) :
    RegionsOk (fun i => RegionL Lin i ∨ RegionL (bufL b0 [35, 35, 35, 41, 31] (termOwn D)) i)
      (fun _ => False) (kidsAt (termKids Lin D b0) [] outs) outs := by
  have hpl : (p1Of D.x).length = 40 := p1Of_length (by simp only [termPointCap]; omega)
  have hpt : (padPoint D.x).length = 40 := padPoint_length (by simp only [termPointCap]; omega)
  have hst : ∀ i, RegionL (Tables.stLin D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x)) i → RegionL Lin i := by
    intro i hi
    obtain ⟨q, hq, h⟩ := hi
    simp only [Tables.stLin, List.mem_cons, List.not_mem_nil, or_false] at hq
    refine hreg i ?_
    rcases hq with rfl | rfl
    · simp only [pt32, List.length_take, hpt] at h; term_region
    · simp only [pt132, List.length_take, hpl] at h; term_region
  rw [termBuf_eq]
  refine regionsOk_kidsAt _ _ _ _ fun j hj _ ht i hi => ?_
  unfold kidAt at ht hi
  simp only [List.nil_append] at ht hi
  have hmem : (termKids Lin D b0).getD j noKid ∈ termKids Lin D b0 := kid_getD_mem hj
  generalize (termKids Lin D b0).getD j noKid = k at ht hi hmem
  simp only [termKids, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hmem
  have buf : ∀ q, q ∈ termBufs D b0 → q.1 ≤ i ∧ i < q.1 + q.2.length →
      RegionL Lin i ∨ RegionL (termBufs D b0) i :=
    fun q hq h => Or.inr ⟨q, hq, h⟩
  rcases hmem with ((rfl | rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | rfl | rfl | rfl
  · rcases regionL_cons_iff hi with h | h
    · exact Or.inl (buf _ (by simp [termBufs]) h)
    · exact Or.inl (Or.inl h)
  · rcases regionL_cons_iff hi with h | h
    · exact Or.inl (buf _ (by simp [termBufs]) h)
    · exact Or.inl (Or.inl h)
  · rcases regionL_cons_iff hi with h | h
    · exact Or.inl (buf _ (by simp [termBufs]) h)
    · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inl (hst i hi))
  · obtain ⟨h3, -, -⟩ := selKid_taken ht
    rw [selKid_lin ht] at hi
    rcases regionL_append hi with h | h
    · rcases regionL_append h with h | h
      · refine Or.inr (Or.inr ⟨3, h3, by rw [termKid3], ?_⟩)
        simpa [stRes] using h
      · exact Or.inl (Or.inl (hst i h))
    · refine Or.inl (Or.inl (hreg i ?_))
      obtain ⟨q, hq, h⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only [gTabW_length] at h
      term_region
  · rcases regionL_cons_iff hi with h | h
    · exact Or.inl (buf _ (by simp [termBufs]) h)
    · exact Or.inl (Or.inl h)
  · refine Or.inl (Or.inl (hreg i ?_))
    obtain ⟨q, hq, h⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · simp only [hrl] at h; term_region
    · simp only [List.length_take, hpl] at h; term_region
    · simp only [hcf] at h; term_region
  · rcases regionL_cons_iff hi with h | h
    · exact Or.inl (buf _ (by simp [termBufs]) h)
    · exact Or.inl (Or.inl h)

/-- **The callees' words are in memory**, given the caller's, the buffers and the entered callees'
results. -/
theorem termKids_mem (Lin : Main.Layout) (D : TermData) (b0 : ℕ) {rd : Reader}
    (outs : List (List E × Main.Layout))
    (hB : MemL rd (bufL b0 [35, 35, 35, 41, 31] (termOwn D))) (hL : MemL rd Lin)
    (hO : MemL rd (outsL (kidsAt (termKids Lin D b0) [] outs) outs))
    (hst : MemL rd (Tables.stLin D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x)))
    (hgt : MemL rd [(D.B.gsq + 34, gTabW)])
    (hrs : MemL rd [(D.B.zv + 39, D.ringPoint), (D.B.pt1, (p1Of D.x).take (D.τ + 6)),
      (D.B.ct, D.coeffs)]) :
    MemL rd (Kid.lins (kidsAt (termKids Lin D b0) [] outs)) := by
  rw [termBuf_eq] at hB
  refine memL_lins_kidsAt _ _ _ fun j hj ho => ?_
  have hmem : (termKids Lin D b0).getD j noKid ∈ termKids Lin D b0 := kid_getD_mem hj
  have hmem' := hmem
  unfold kidAt
  simp only [List.nil_append]
  generalize (termKids Lin D b0).getD j noKid = k at hmem ⊢
  simp only [termKids, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hmem
  have cons : ∀ q, q ∈ termBufs D b0 → MemL rd (q :: Lin) :=
    fun q hq q' hq' => by
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact hB _ hq
      · exact hL _ hq'
  rcases hmem with ((rfl | rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | rfl | rfl | rfl
  · exact cons _ (by simp [termBufs])
  · exact cons _ (by simp [termBufs])
  · exact cons _ (by simp [termBufs])
  · exact hst
  · by_cases ht : (selKid D c (outs.take j)).taken = true
    · rw [selKid_lin ht]
      obtain ⟨h3, -, -⟩ := selKid_taken ht
      have := memL_outsL_at hO 3 (by rw [termKids_length]; omega) (by omega)
        (by rw [termKid3])
      exact Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨by simpa [stRes] using this, hst⟩, hgt⟩
    · have hn : ¬ Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) (stRes (outs.take j)).1
          (stRes (outs.take j)).2 := fun h => ht (@decide_eq_true _ (Classical.propDecidable _) h)
      show MemL rd (@ite _ _ (Classical.propDecidable _) _ _)
      rw [@ite_neg' _ _ (Classical.propDecidable _) _ _ hn]
      intro q hq; simp at hq
  · exact cons _ (by simp [termBufs])
  · exact hrs
  · exact cons _ (by simp [termBufs])

end
end LeanVM.Guest.B1.VerifySub

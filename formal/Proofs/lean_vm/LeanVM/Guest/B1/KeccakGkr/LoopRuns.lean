/-
  LeanVM.Guest.B1.KeccakGkr.LoopRuns

  A loop whose iterations each keep one state run in their frame, complete and placed.
-/

module

public import LeanVM.Guest.B1.Common.Demands
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# Loops keeping a state run an iteration

A five-parameter loop (`[g^k, g^m, a₂, a₃, a₄]`, iteration `k` of `m` continuing while
`g^(k+1) ≠ g^m`) whose body is atoms, one `frameAddr` of a 13-cell run `r`, then its self-call. Its
iteration `k`'s frame at `fp`, the run sits at `fp + cert f r`, holding `St (k + 1)`.

* `loopOut`: the runs iterations `k ..< m` return.
* `loopRuns_completeAtLR`: given each iteration's honest valuation on its words `Lin k a fp` (`a`
  the run of the state it starts from) and the next iteration's words read from its own and its
  run, the iterations from `k` on are complete (`CompleteAtLRDem`), returning their runs.
* `loopRuns_completeAtFBT`: the loop entered, `CompleteAtFBT`, by trees exact at every node when the
  loop is `ExactOk`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The runs iterations `k ..< m` return, iteration `k`'s frame at `fp`: iteration `k + i`'s run
at `fp + i·fs f + cert f r`, holding `St (k + i + 1)`. -/
def loopOut (fs : FnId → ℕ) (cert : FnId → V → ℕ) (f : FnId) (r : ℕ) (St : ℕ → KeccakState)
    (m k fp : ℕ) : Main.Layout :=
  (List.range (m - k)).map fun i ↦ (fp + i * fs f + cert f (.n r), cellsList (St (k + i + 1)))

theorem loopOut_succ {f : FnId} {r : ℕ} {St : ℕ → KeccakState} {m k fp : ℕ} (hk : k < m) :
    loopOut fs cert f r St m k fp =
      (fp + cert f (.n r), cellsList (St (k + 1))) :: loopOut fs cert f r St m (k + 1) (fp + fs f) := by
  have := hk
  unfold loopOut
  rw [show m - k = m - (k + 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply]
    rw [show fp + (i + 1) * fs f = fp + fs f + i * fs f by ring,
      show k + (i + 1) + 1 = k + 1 + i + 1 by omega]

theorem loopOut_last {f : FnId} {r : ℕ} {St : ℕ → KeccakState} {m k fp : ℕ} (hk : k + 1 = m) :
    loopOut fs cert f r St m k fp = [(fp + cert f (.n r), cellsList (St (k + 1)))] := by
  have := hk
  unfold loopOut
  rw [show m - k = 1 by omega]
  simp

theorem cellsList_length (S : KeccakState) : (cellsList S).length = 13 := rfl

/-- **`CompleteAtLRDem` by any weaker tree predicate.** -/
theorem CompleteAtLRDem.mono_T {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ} {Bd : ℕ → Prop}
    (h : CompleteAtLRDem fs cert κ f Lin args Out T B Bd) (hT : ∀ rd t, T rd t → T' rd t) :
    CompleteAtLRDem fs cert κ f Lin args Out T' B Bd := fun fp c hc =>
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp c hc
  ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t hTt⟩⟩

/-- **A callee of `ExactOk` gains `exT`.** -/
theorem CompleteAtFBT.toE {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert κ f Lin args Out T B) (hg : ExactOk f) :
    CompleteAtFBT fs cert κ f Lin args Out exT B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, _⟩ := hr rd hl hm
    ⟨t, ht, every_exact_of_ok hg ht.2.1 ht.1⟩⟩

theorem loadHolds_ptr_add {rd : Reader} {b n k : ℕ} {v : E} :
    LoadHolds rd (ptr (b + n)) k v ↔ LoadHolds rd (ptr b) (n + k) v := by
  rw [ptr_add, loadHolds_mul_gen_pow]

theorem gen_succ_add_ne {k m : ℕ} (hk : k + 1 < m) (hm : m < 2 ^ 64 - 1) :
    gen ^ k * gen + gen ^ m ≠ 0 := by
  rw [← pow_succ]
  intro h
  have := gen_pow_inj (by omega) hm (e_add_eq_zero_iff.mp h)
  omega

/-- The six-parameter loop body: atoms, then the self-call on `[c_x, 1, …, 5]` guarded by `c₀`. -/
def loopBody (pre : List Stmt) (c0 cx : ℕ) (f : FnId) : List Stmt :=
  pre ++ [.callIf (.n c0) f [.n cx, .n 1, .n 2, .n 3, .n 4], .ret []]

/-- **The iterations of a loop keeping one state run each, from `k` on**: iteration `k`'s
words `Lin k a fp` (the run it starts from at `a`), its run at `fp + cert f r` holding
`St (k + 1)`, its successor's words read from its own and its run. -/
theorem loopRuns_completeAtLR {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) (κ : ℕ) {pre : List Stmt} {c0 cx p r : ℕ}
    (hb : fn.body = loopBody pre c0 cx f) (hpar : fn.params = loopParams) (hat : AllAtoms pre)
    (hrun : Stmt.atom (.frameAddr (.n p) (vRun r 13)) ∈ pre)
    (hfa : pre.filterMap Main.Stmt.addrS = [(.n p, .n r)])
    (hal : pre.filterMap Main.Stmt.allocSz = []) (hnl : pre.all noLoadIte = true)
    (hfit : cert f (.n r) + 13 ≤ fs f) {m : ℕ} (hm : m < 2 ^ 64 - 1) (a2 a3 a4 : E)
    (St : ℕ → KeccakState) (Lin : ℕ → ℕ → ℕ → Main.Layout)
    (hit : ∀ k < m, ∀ a fp rd, MemL rd (Lin k a fp) →
      ReadsAt rd (ptr (fp + cert f (.n r))) (cellsList (St (k + 1))) →
      ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ m, a2, a3, a4] ∧
        (∀ x, Stmt.atom x ∈ pre → x.Holds rd σ) ∧ σ (.n c0) = gen ^ k * gen + gen ^ m ∧
        σ (.n cx) = gen ^ k * gen ∧ σ (.n p) = ptr (fp + cert f (.n r)) ∧
        ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin k a fp) i ∨ RegionL [(fp + cert f (.n r), cellsList (St (k + 1)))] i))
    (hmem : ∀ k, k + 1 < m → ∀ a fp rd, MemL rd (Lin k a fp) →
      ReadsAt rd (ptr (fp + cert f (.n r))) (cellsList (St (k + 1))) →
      MemL rd (Lin (k + 1) (fp + cert f (.n r)) (fp + fs f)))
    (hreg : ∀ k, k + 1 < m → ∀ a fp i, RegionL (Lin (k + 1) (fp + cert f (.n r)) (fp + fs f)) i →
      RegionL (Lin k a fp) i ∨ RegionL [(fp + cert f (.n r), cellsList (St (k + 1)))] i) :
    ∀ k < m, ∀ a, CompleteAtLRDem fs cert κ f (Lin k a) [gen ^ k, gen ^ m, a2, a3, a4]
      (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert f r St m k fp) ∧ Ldem = [])
      (fun _ _ ↦ True) ((m - k) * fs f + fs (tailKey f))
      (· ≤ (m - k) * fs f + fs (tailKey f)) := by
  have hst : pre.all Stmt.flat = true := List.all_eq_true.mpr fun s hs ↦ by
    obtain ⟨a, rfl⟩ := hat s hs; rfl
  have hcalls : ∀ σ : Val, flatCalls pre σ = [] := fun σ ↦ by
    unfold flatCalls
    rw [List.filterMap_eq_nil_iff.mpr fun s hs ↦ by obtain ⟨a, rfl⟩ := hat s hs; rfl]
    rfl
  have hruns : ∀ σ : Val, (.n r, 13) ∈ runs (pre.flatMap (flEvs σ)) := fun σ ↦
    List.mem_filterMap.mpr ⟨.atom (.frameAddr (.n p) (vRun r 13)),
      List.mem_flatMap.mpr ⟨_, hrun, List.mem_singleton_self _⟩, rfl⟩
  have hlen : ∀ fp, (fp + cert f (.n r)) + (cellsList (St 0)).length ≤ fp + fs f := fun fp ↦ by
    rw [cellsList_length]; omega
  suffices step : ∀ k < m, (k + 1 < m → ∀ a', CompleteAtLRDem fs cert κ f (Lin (k + 1) a')
      [gen ^ (k + 1), gen ^ m, a2, a3, a4]
      (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert f r St m (k + 1) fp) ∧ Ldem = [])
      (fun _ _ ↦ True) ((m - (k + 1)) * fs f + fs (tailKey f))
      (· ≤ (m - (k + 1)) * fs f + fs (tailKey f))) → ∀ a, CompleteAtLRDem fs cert κ f (Lin k a)
      [gen ^ k, gen ^ m, a2, a3, a4]
      (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert f r St m k fp) ∧ Ldem = [])
      (fun _ _ ↦ True) ((m - k) * fs f + fs (tailKey f)) (· ≤ (m - k) * fs f + fs (tailKey f)) by
    have key : ∀ d k, k + 1 + d = m → ∀ a, CompleteAtLRDem fs cert κ f (Lin k a)
        [gen ^ k, gen ^ m, a2, a3, a4]
        (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert f r St m k fp) ∧ Ldem = [])
        (fun _ _ ↦ True) ((m - k) * fs f + fs (tailKey f)) (· ≤ (m - k) * fs f + fs (tailKey f)) := by
      intro d
      induction d with
      | zero => intro k hk; exact step k (by omega) fun h ↦ absurd h (by omega)
      | succ d ih => intro k hk; exact step k (by omega) fun _ ↦ ih (k + 1) (by omega)
    intro k hk
    exact key (m - 1 - k) k (by omega)
  intro k hk IH a
  set tk := decide (k + 1 < m) with htk
  have hB : (m - k) * fs f + fs (tailKey f) =
      fs f + if tk then (m - (k + 1)) * fs f + fs (tailKey f) else fs (tailKey f) := by
    by_cases h : k + 1 < m
    · simp only [htk, h, decide_true, ↓reduceIte]
      rw [show m - k = m - (k + 1) + 1 by omega, Nat.succ_mul]; ring
    · simp only [htk, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show m - k = 1 by omega, Nat.one_mul]
  rw [hB]
  refine CompleteAtLRDem.mono_T (loop_stepDem (fs := fs) (cert := cert) hf hl κ (Lin k a)
    [gen ^ k, gen ^ m, a2, a3, a4] hb hst hnl
    (fun fp _ ↦ [(fp + cert f (.n r), cellsList (St (k + 1)))]) (fun _ _ ↦ [])
    (fun fp _ q hq ↦ by
      simp only [List.append_nil, List.mem_singleton] at hq
      subst hq
      exact ⟨by simp, by rw [cellsList_length]; omega⟩)
    (fun _ _ ↦ by simp [DisjL])
    (fun _ ↦ []) [] 0 (fun _ _ ↦ True) (fun _ ↦ trivial) (fun _ ↦ le_rfl) tk
    (fun _ _ _ _ ↦ [gen ^ (k + 1), gen ^ m, a2, a3, a4])
    (fun fp _ _ _ ↦ Lin (k + 1) (fp + cert f (.n r)))
    (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert f r St m (k + 1) fp) ∧ Ldem = [])
    (fun _ _ _ _ h ↦ h.1.1) ((m - (k + 1)) * fs f + fs (tailKey f))
    (· ≤ (m - (k + 1)) * fs f + fs (tailKey f))
    (fun h fp _ _ _ ↦ IH (by simpa [htk] using h) (fp + cert f (.n r)))
    (· ≤ fs f + if tk then (m - (k + 1)) * fs f + fs (tailKey f) else fs (tailKey f))
    (fun x h1 h2 y hy ↦ by
      by_cases h : k + 1 < m
      · have := h1 (by simp [htk, h])
        simp only [htk, h, decide_true, ↓reduceIte]
        omega
      · have := h2 (by simp [htk, h])
        simp only [htk, h, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega)
    (fun _ _ _ _ _ ↦ []) (fun _ _ _ _ _ ↦ [])
    (fun fp rets Lout Ldem ↦ (rets = [] ∧ Lout = loopOut fs cert f r St m k fp) ∧ Ldem = [])
    (fun _ _ _ _ ↦ True) ?_) fun _ _ _ ↦ trivial
  intro fp fps outs dems rest hlf hld ho hrest
  match outs, ho with
  | _ :: _, h => simp [atAllD, OutsOk] at h
  | [], _ =>
  have hrest' : tk = true → rest = (loopOut fs cert f r St m (k + 1) (fp + fs f), []) := fun h ↦ by
    obtain ⟨_, ⟨-, h1⟩, h2⟩ := hrest h
    exact Prod.ext h1 h2
  refine ⟨⟨⟨rfl, ?_⟩, rfl⟩, fun rd hlow hRL hLin _ _ hR1 ↦ ?_⟩
  · by_cases h : k + 1 < m
    · have e := hrest' (by simp [htk, h])
      simp only [htk, h, decide_true, ↓reduceIte, e, List.singleton_append]
      exact (loopOut_succ hk).symm
    · simp only [htk, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact (loopOut_last (by omega)).symm
  have hRun : ReadsAt rd (ptr (fp + cert f (.n r))) (cellsList (St (k + 1))) :=
    hRL _ (List.mem_append_left _ (List.mem_singleton_self _))
  obtain ⟨σ, hp, hall, hc0, hcx, hpv, hlds⟩ := hit k hk a fp rd hLin hRun
  rw [loopParams] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hp
  obtain ⟨p0, p1, p2, p3, p4, -⟩ := hp
  refine ⟨fun q hq ↦ by simp [atAllD, Kid.lins] at hq, fun h ↦ ?_, by simp [atAllD, RegionsOk],
    fun h i hi ↦ ?_, σ, ?_, fun s hs ↦ by obtain ⟨x, rfl⟩ := hat s hs; trivial, ?_, hal,
    ?_, fun i hi ↦ ⟨(.n r, 13), hruns σ, ?_⟩, by rw [hcalls]; simp [atAllD, CallsMatch], ?_, ?_,
    ?_, trivial⟩
  · obtain rfl := hrest' h
    rw [List.append_nil]
    exact hmem k (by simpa [htk] using h) a fp rd hLin hRun
  · obtain rfl := hrest' h
    rw [List.append_nil] at hi
    rcases hreg k (by simpa [htk] using h) a fp i hi with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inl (by simpa using h')))
  · rw [hpar, loopParams]
    simp [p0, p1, p2, p3, p4]
  · rw [hb, loopBody, holdsList_append]
    refine ((holdsList_atoms hat _ _).2 ⟨hall, ?_⟩)
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_nil]
    refine ⟨?_, fun _ ↦ trivial, trivial⟩
    rw [hc0]
    exact isInK_add (isInK_mul (gen_pow_isInK _) (by simpa using gen_pow_isInK 1)) (gen_pow_isInK _)
  · rw [hfa]
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact hpv
  · obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [List.append_nil, List.mem_singleton] at hq
    subst hq
    simp only [cellsList_length] at h2
    exact ⟨h1, h2⟩
  · rw [hc0]
    by_cases h : k + 1 < m
    · simp only [htk, h, decide_true, iff_true]
      exact gen_succ_add_ne h hm
    · simp only [htk, h, decide_false, Bool.false_eq_true, iff_false, not_not]
      rw [← pow_succ, show k + 1 = m by omega]
      exact e_add_self _
  · simp [hcx, p1, p2, p3, p4, pow_succ]
  · intro q hq
    obtain ⟨i, hi, h⟩ := hlds q hq
    refine ⟨i, hi, ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (by simpa using h)))

/-- Iteration `i < m` of the loop writes its output state at its frame's certificate slot. -/
theorem mem_loopOut {f : FnId} {r : ℕ} {St : ℕ → KeccakState} {m fp i : ℕ} (hi : i < m) :
    (fp + i * fs f + cert f (.n r), cellsList (St (0 + i + 1))) ∈ loopOut fs cert f r St m 0 fp :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

end
end LeanVM.Guest.B1.VerifySub

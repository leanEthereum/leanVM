/-
  LeanVM.Guest.B1.Pcs.Obs

  A function's honest valuation from its forward condition, the values a placed proof reads of it
  given as parameters; and a straight leaf placed by such a valuation.
-/

module

public import LeanVM.Guest.B1.Pcs.RunLeaf
public import LeanVM.Guest.Budget.BoundedE
public import LeanVM.Core.Memory.Straight
public import LeanVM.Guest.Memory.PopsNil
public import LeanVM.Core.Memory.Tree
public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.B1.Pcs.ByteNat
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.NormNum
import LeanVM.Guest.Memory.GuestWf

/-!
# A valuation with observed values

A placed proof builds its tree at a valuation of the function's values, and reads of it the words
of some values: a hint's cells (its pops, its exactness), a load's pointer (its region), a call's
arguments (its callee's tree), a `HeapBuf`'s pointer, a branch's condition. A call's returns are
read through the call relation, which the forward condition leaves free. The
forward condition (`vc`) has no valuation. `obsFn fn obs` is `fn` with the values `obs` as further
parameters: its relation at `args ++ R` is a valuation of `fn`'s own body with `obs.map σ = R`
(`sem_obs`), and `vc` computes it with the observed values' words given. So the honest valuation
needs no template of the body and no number of a value.

* `obsL`: the values a placed proof reads of a block, in the block's order: the cells of its
  window and witness hints, its `HeapBuf`s' pointers, its loads' pointers, its calls' arguments,
  its conditions, and the values every arm of a `match` sets (`sharedDests`);
  `dedupV`: without the parameters and repetitions;
* `winHints`, `isWinB`: a block's window hints into frame cells, the computed hints a leaf's
  valuation makes exact (`mem_winHints`);
* **`leaf_complete`**: a straight body with no call, no `HeapBuf` and no witness hint is complete
  placed within its frame, by a tree that pops nothing and is exact, from a valuation on each
  memory: its body holds, its loads are in the caller's words and its window hints are exact.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Prover.Exec (wordNat)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Observed values -/

/-- `fn` with the values `obs` read as parameters after its own. -/
def obsFn (fn : Fn) (obs : List V) : Fn := ⟨fn.id, fn.params ++ obs, fn.body⟩

/-- **The observed function's relation is a valuation of the function's body** with the observed
values' words. -/
theorem sem_obs {C : CallRel} {rd : Reader} {fn : Fn} {obs : List V} {args R rets : List E}
    (hl : fn.params.length = args.length) (h : (obsFn fn obs).Sem C rd (args ++ R) rets) :
    ∃ σ : Val, fn.params.map σ = args ∧ obs.map σ = R ∧
      Stmt.HoldsList C rd σ fn.body False (fun rs ↦ rs = rets) := by
  obtain ⟨σ, hp, hb⟩ := h
  have hp' : fn.params.map σ ++ obs.map σ = args ++ R := by
    rw [← List.map_append]
    exact hp
  obtain ⟨h1, h2⟩ := List.append_inj hp' (by rw [List.length_map]; exact hl)
  exact ⟨σ, h1, h2, hb⟩

/-- Whether `n` is in `l`. -/
def memIdx (n : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => bif Nat.beq n a then true else memIdx n as

/-- `vs` without the values of an index in `seen` and without repetitions. -/
def dedupV : List ℕ → List V → List V
  | _, [] => []
  | seen, v :: vs => bif memIdx v.idx seen then dedupV seen vs else v :: dedupV (v.idx :: seen) vs

/-- The values an atom of an arm sets: a constant's, a copy's. -/
def armDest : Stmt → List V
  | .atom (.const d _) => [d]
  | .atom (.copy d _) => [d]
  | _ => []

/-- Whether `v` is in `vs`, by index. -/
def memV (v : V) (vs : List V) : Bool := memIdx v.idx (vs.map (·.idx))

/-- The values every arm sets, in the first arm's order. -/
def sharedDests : List (List Stmt) → List V
  | [] => []
  | a :: as => (a.flatMap armDest).filter fun v ↦ as.all fun b ↦ memV v (b.flatMap armDest)

/-- The values a placed proof reads of an atom: a hint's cells, a `HeapBuf`'s pointer, a load's
pointer. -/
def obsA : Atom → List V
  | .hint (.alloc d _) => [d]
  | .hint (.allocDyn d _) => [d]
  | .hint (.witness _ (.stack vs)) => vs
  | .hint (.windowsExp _ _ _ _ (.stack ds)) => ds
  | .load _ p _ => [p]
  | _ => []

mutual
/-- The values a placed proof reads of a statement. -/
def obsS : Stmt → List V
  | .atom a => obsA a
  | .call _ args _ => args
  | .callIf c _ args => c :: args
  | .ite c z n => c :: (obsL z ++ obsL n)
  | .match_ x arms => x :: sharedDests arms
  | .dispatch x _ args _ => x :: args
  | .ret _ => []

/-- **The values a placed proof reads of a block**, in its order. -/
def obsL : List Stmt → List V
  | [] => []
  | s :: ss => obsS s ++ obsL ss
end

/-- **The observed values of a function**: `obsL` of its body, without its parameters and without
repetitions. -/
def fnObs (fn : Fn) : List V := dedupV (fn.params.map (·.idx)) (obsL fn.body)

/-! ## Window hints -/

/-- A window hint into frame cells: its value, start, width, count and cells. -/
def winA : Atom → Option (V × ℕ × ℕ × ℕ × List V)
  | .hint (.windowsExp v s w c (.stack ds)) => some (v, s, w, c, ds)
  | _ => none

/-- A window hint into frame cells. -/
def isWinB (a : Atom) : Bool := (winA a).isSome

/-- A block's window hints into frame cells. -/
def winHints (ss : List Stmt) : List (V × ℕ × ℕ × ℕ × List V) := (atomsOf ss).filterMap winA

theorem winA_spec {a : Atom} {w : V × ℕ × ℕ × ℕ × List V} (h : winA a = some w) :
    a = .hint (.windowsExp w.1 w.2.1 w.2.2.1 w.2.2.2.1 (.stack w.2.2.2.2)) := by
  cases a with
  | hint x =>
    cases x with
    | windowsExp v s wd c d =>
      cases d with
      | stack ds =>
        simp only [winA, Option.some.injEq] at h
        subst h
        rfl
      | heap p off len => simp [winA] at h
    | _ => simp [winA] at h
  | _ => simp [winA] at h

/-- A window hint of a block is one of its `winHints`. -/
theorem mem_winHints {ss : List Stmt} {a : Atom} (ha : Stmt.atom a ∈ ss) (hw : isWinB a = true) :
    ∃ w ∈ winHints ss, a = .hint (.windowsExp w.1 w.2.1 w.2.2.1 w.2.2.2.1 (.stack w.2.2.2.2)) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hw
  exact ⟨w, List.mem_filterMap.mpr ⟨a, mem_atomsOf.mpr ha, hw⟩, winA_spec hw⟩

/-- **The windows of a word**, as a window hint writes them: `count` windows of `width` bits from
the bit `start`, each in the exponent. -/
def winWords (x : E) (start width count : ℕ) : List E :=
  (List.range count).map fun i ↦ ofK (g ^ ((wordNat x >>> (start + i * width)) % 2 ^ width))

/-- An atom of a straight block's events is a statement of the block. -/
theorem atom_of_mem_slEvs {σ : Val} {ss : List Stmt} {a : Atom}
    (h : Ev.atom a ∈ ss.flatMap (slEvs σ)) : Stmt.atom a ∈ ss := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  cases s with
  | atom b =>
    simp only [slEvs, List.mem_singleton, Ev.atom.injEq] at he
    exact he ▸ hs
  | callIf c f args => by_cases hc : σ c = 0 <;> simp [slEvs, hc] at he
  | _ => simp [slEvs] at he

/-! ## A body's final `ret` -/

/-- What a block's final `ret` returns, if it ends with one. -/
def lastRet? : List Stmt → Option (List V)
  | [] => none
  | [s] => match s with
    | .ret vs => some vs
    | _ => none
  | _ :: s :: ss => lastRet? (s :: ss)

/-- What a block's final `ret` returns. -/
def retOf (ss : List Stmt) : List V := (lastRet? ss).getD []

theorem split_of_lastRet : ∀ {ss : List Stmt} {vs : List V}, lastRet? ss = some vs →
    ss = ss.dropLast ++ [Stmt.ret vs]
  | [], _, h => by simp [lastRet?] at h
  | [s], vs, h => by
    cases s with
    | ret ws =>
      simp only [lastRet?, Option.some.injEq] at h
      subst h
      rfl
    | _ => simp [lastRet?] at h
  | a :: s :: ss, vs, h => by
    rw [lastRet?] at h
    rw [List.dropLast_cons_cons, List.cons_append, ← split_of_lastRet h]

/-- **A block ending with a `ret`** is its statements before it, then the `ret`. -/
theorem body_split {ss : List Stmt} (h : (lastRet? ss).isSome = true) :
    ss = ss.dropLast ⧺ [.ret (retOf ss)] := by
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp h
  rw [retOf, hvs, Option.getD_some]
  exact split_of_lastRet hvs

/-! ## Loads through observed pointers -/

/-- **A block's loads are at the offset `0` through the pointers `ptrs`**, whose words satisfy
`P`. -/
theorem loads_in {σ : Val} {pre : List Stmt} {ptrs : List V} {Rp : List E} {P : E → Prop}
    (hk : ((pre.filterMap stmtLoad?).all fun q ↦ decide (q.2 = 0) && decide (q.1 ∈ ptrs)) =
      true)
    (hm : ptrs.map σ = Rp) (hP : ∀ w ∈ Rp, P w) :
    ∀ q ∈ pre.filterMap stmtLoad?, q.2 = 0 ∧ P (σ q.1) := by
  intro q hq
  have h := List.all_eq_true.mp hk q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, hP _ (hm ▸ List.mem_map_of_mem h.2)⟩

/-- **Eight windows of eight bits are a number's bytes**, in the exponent. -/
theorem winWords_bytes (x : E) (s : ℕ) :
    winWords x s 8 8 = (digits8 (wordNat x >>> s)).map (gen ^ ·) := by
  rw [winWords, digits8, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  show ofK (g ^ ((wordNat x >>> (s + i * 8)) % 2 ^ 8)) = gen ^ ((wordNat x >>> s) / 256 ^ i % 256)
  have e : (wordNat x >>> (s + i * 8)) % 2 ^ 8 = (wordNat x >>> s) / 256 ^ i % 256 := by
    rw [Nat.shiftRight_add]
    generalize wordNat x >>> s = N
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul']
    norm_num
  rw [e, gen_pow_eq_ofK]

/-! ## A straight body's loads -/

/-- A statement's load: its pointer and offset. -/
def stmtLoad? : Stmt → Option (V × ℕ)
  | .atom (.load _ p off) => some (p, off)
  | _ => none

theorem loadAddrs_straight (σ : Val) : ∀ pre : List Stmt, pre.all Memory.Stmt.straight = true →
    loadAddrs σ (pre.flatMap (slEvs σ)) =
      (pre.filterMap stmtLoad?).map fun q ↦ (σ q.1).limb 0 * addressOfIndex q.2
  | [], _ => rfl
  | s :: pre, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := loadAddrs_straight σ pre h.2
    simp only [loadAddrs, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih]
    match s, h.1 with
    | .atom a, _ => cases a <;> rfl
    | .call f args rets, _ => rfl
    | .callIf c f args, _ => by_cases hc : σ c = 0 <;>
      simp [slEvs, hc, Ev.loadAddr?, stmtLoad?, List.filterMap_cons, List.filterMap_nil]

/-! ## A straight leaf -/

/-- **A straight leaf placed by its honest valuation**: a body of atoms and a `ret`, with no
`HeapBuf`, no `frameAddr` and no witness hint, whose computed hints are window hints into frame
cells or pinned by the next atom, is complete placed within its frame, by a tree that pops nothing
and is exact at its node. On each memory holding the caller's words, some valuation takes the
parameters to `args`, makes the body hold and return `rets`, loads the caller's words only, and
gives each window hint the windows of its value. -/
theorem leaf_complete {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hl : coreProgram.loop f = false) {pre : List Stmt}
    {vs : List V} (hb : fn.body = pre ⧺ [.ret vs]) (hst : pre.all Memory.Stmt.straight = true)
    (ha : pre.filterMap Memory.Stmt.allocSz = []) (hd : pre.filterMap Memory.Stmt.addrS = [])
    (hc : pre.filterMap Memory.Stmt.callS = []) (hnw : Stmt.noWitList fn.body = true)
    (hpin : Stmt.blockNextOk (fun a ↦ isComputed a && !isWinB a) pinsInverse fn.body = true)
    {Lin : Layout} {args rets : List E}
    (hσ : ∀ rd, LowDef κ rd → MemL rd Lin → ∃ σ : Val, fn.params.map σ = args ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False (fun rs ↦ rs = rets) ∧
      (∀ q ∈ pre.filterMap stmtLoad?, ∃ i,
        (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ RegionL Lin i) ∧
      ∀ w ∈ winHints pre, w.2.2.2.2.map σ = winWords (σ w.1) w.2.1 w.2.2.1 w.2.2.2.1) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) (PopsExact []) (fs f) := by
  intro fp
  refine ⟨fs f, [], rets, [], le_rfl, ⟨rfl, rfl⟩, fun q hq ↦ absurd hq (by simp), disj_nil,
    fun rd hlow hL ↦ ?_⟩
  have hLin : MemL rd Lin := by simpa using hL
  have h := relAtInT_leafBE (fs := fs) (cert := cert) (Q := fun rd ↦ ExactAt coreProgram rd)
    hf hl κ Lin args rets [] (fun _ ↦ []) (fun _ ↦ []) (fun _ ↦ List.Forall₂.nil) ?_ fp rd hlow
    (fun q hq ↦ absurd hq (by simp [bufL])) hLin
  · have h' : RelAtInT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp (fs f) f args rets
        (fun t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) := by
      simpa only [List.sum_nil, Nat.add_zero] using h
    obtain ⟨t, ht, hp, hE⟩ := h'
    exact ⟨t, ht, by rw [hp]; exact SameStreams.refl _, hE⟩
  clear hlow hLin hL rd fp
  intro fp rd hlow _ hLin
  obtain ⟨σ, hp, hh, hld, hwin⟩ := hσ rd hlow hLin
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  have hw : walk σ fn.body = .ret (pre.flatMap (slEvs σ)) vs := by
    rw [hb]
    exact Memory.walk_straight σ vs pre hst
  rw [hw] at hsat
  obtain ⟨i1, i2, i3, i4⟩ := Memory.straight_parts σ pre hst
  rw [ha] at i1 i2
  rw [hd] at i3
  rw [hc] at i4
  have hes : ∀ e ∈ pre.flatMap (slEvs σ), e.Holds rd σ := fun e he ↦ (hsat.1 e he).1
  have hnw' := walk_noWit (σ := σ) _ hnw
  rw [hw] at hnw'
  refine ⟨σ, pre.flatMap (slEvs σ), vs, hp, hw, hsat.2, hes, i4, i3, i2, by rw [i1]; rfl,
    fun A hA ↦ ?_, splice_nil_of _ _ hnw' (by simp),
    exactAt_of_walk hf hw (exact_of_pinned_except (p2 := isWinB) hpin hw hes fun a hae hwa ↦ ?_)⟩
  · rw [loadAddrs_straight σ _ hst] at hA
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    obtain ⟨i, hi, hR⟩ := hld q hq
    exact ⟨i, hi, Or.inr hR⟩
  · obtain ⟨w, hw', rfl⟩ := mem_winHints (atom_of_mem_slEvs hae) hwa
    exact hwin w hw'

end
end LeanVM.Guest.B1.Pcs

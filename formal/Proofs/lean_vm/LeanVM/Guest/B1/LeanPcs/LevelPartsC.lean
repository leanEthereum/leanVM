/-
  LeanVM.Guest.B1.LeanPcs.LevelPartsC

  What a leanPCS level's range checks, dispatches and inline grind ask of an honest valuation, for
  the level before the final one and the final one alike.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LevelParts
public import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Whir.Commit
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Core.Value.Bits
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The parts a level and the final level share, completely

The converses of `lean_pcs_level` and `lean_pcs_final` build the body's honest valuation, run by run: each
sub-template of the body takes its values from its first one on, and the valuation holds its honest
words there.

* `RunIs σ b l`: the valuation `σ` holds the words `l` from the value `b` on; `valOfRuns`,
  **`valOfRuns_run`**: the valuation of a list of runs in the order of their values holds each;
* `rcRun`, **`rcOk_of_run`**, `rcT_complete`: a range check `assert log(x) < n` holds at `x = g^e`,
  `e < n`, on a memory defined below `2^κ ≥ n` (`LowDef`), at the honest words `rcLow`;
* `pinRun`, `pinT_complete`: the pin of a tree's root holds where the record holds the root's two
  scalars;
* `dispatch_of`: a dispatch on `g^k` holds where its arm `k` does;
* `gcRun`, **`queryGrind_complete`**, `queryGrind_holds`: the inline query grind holds at the
  grind's honest values (`gcVals`) on a lane of `K` that passes the proof of work;
* `packRun`, `cellRun`, `padRun`, `challengeRun`, `lanesRun` and their lemmas: the runs of the
  sponge's sub-templates; `permA_holds_runs`, `addrT_holds_of`, `stLoadOk_of`: a permutation's
  atom, the address of its output run and the loads of its capacity, at a valuation holding the
  states' cells;
* `levelSqueezes_lt`: the squeezes the record stores pass the level's range check, one kernel
  check.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (queryGrind AllOk StmtOk allOk_cons allOk_nil holdsList_flat
  gcInlineT_flat)
open _root_.LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## An honest valuation by its runs -/

/-- `σ` holds the words `l` from the value `b` on. -/
def RunIs (σ : Val) (b : ℕ) (l : List E) : Prop := ∀ i < l.length, σ (.n (b + i)) = l.getD i 0

theorem RunIs.head {b : ℕ} {x : E} {l : List E} (h : RunIs σ b (x :: l)) : σ (.n b) = x :=
  h 0 (Nat.succ_pos _)

/-- A run's word at the offset `i`, the bound by evaluation (`rfl`). -/
theorem RunIs.get {b : ℕ} {l : List E} (h : RunIs σ b l) (i : ℕ)
    (hi : Nat.blt i l.length = true) : σ (.n (b + i)) = l.getD i 0 :=
  h i (by rwa [Nat.blt_eq] at hi)

/-- The values of a run hold its words. -/
theorem RunIs.map_vRun {b : ℕ} {l : List E} (h : RunIs σ b l) : (vRun b l.length).map σ = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  rw [List.getElem_map, getElem_vRun, h i h2, List.getD_eq_getElem _ 0 h2]

/-- **The valuation of a list of runs**: each run's words from its first value on, `0`
elsewhere. -/
def valOfRuns : List (ℕ × List E) → Val
  | [] => fun _ ↦ 0
  | r :: rs => setl (valOfRuns rs) r.1 r.2

/-- The runs lie in the order of their values from `lo` on, none over the next. -/
def runsFrom (lo : ℕ) : List (ℕ × List E) → Bool
  | [] => true
  | r :: rs => Nat.ble lo r.1 && runsFrom (r.1 + r.2.length) rs

/-- The run of `rs` from the value `b`, none where no run starts. -/
def runOf : List (ℕ × List E) → ℕ → List E
  | [], _ => []
  | r :: rs, b => if r.1 = b then r.2 else runOf rs b

theorem runsFrom_le {lo : ℕ} :
    ∀ {rs : List (ℕ × List E)}, runsFrom lo rs = true → ∀ r ∈ rs, lo ≤ r.1
  | [], _, _, hr => absurd hr List.not_mem_nil
  | r :: rs, h, r', hr => by
    simp only [runsFrom, Bool.and_eq_true] at h
    have h1 : lo ≤ r.1 := Nat.le_of_ble_eq_true h.1
    rcases List.mem_cons.mp hr with hr | hr
    · rw [hr]
      exact h1
    · exact le_trans (le_trans h1 (Nat.le_add_right _ _)) (runsFrom_le h.2 r' hr)

theorem runOf_start :
    ∀ {rs : List (ℕ × List E)} {b i : ℕ}, i < (runOf rs b).length → ∃ r ∈ rs, r.1 = b
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, b, i, h => by
    rw [runOf] at h
    by_cases hb : r.1 = b
    · exact ⟨r, List.mem_cons_self, hb⟩
    · rw [ite_eq_right hb] at h
      obtain ⟨r', hm, hb'⟩ := runOf_start h
      exact ⟨r', List.mem_cons_of_mem _ hm, hb'⟩

/-- **A valuation of runs in order holds each of them.** -/
theorem valOfRuns_run {lo : ℕ} {rs : List (ℕ × List E)} (h : runsFrom lo rs = true) (b : ℕ) :
    RunIs (valOfRuns rs) b (runOf rs b) := by
  induction rs generalizing lo with
  | nil => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | cons r rs ih =>
    simp only [runsFrom, Bool.and_eq_true] at h
    rw [runOf]
    by_cases hb : r.1 = b
    · rw [ite_eq_left hb, ← hb]
      intro i hi
      show setl (valOfRuns rs) r.1 r.2 (.n (r.1 + i)) = _
      exact setl_at hi
    · rw [ite_eq_right hb]
      intro i hi
      obtain ⟨r', hm, rfl⟩ := runOf_start hi
      have hle := runsFrom_le h.2 r' hm
      show setl (valOfRuns rs) r.1 r.2 (.n (r'.1 + i)) = _
      rw [setl_ge (le_trans hle (Nat.le_add_right _ _))]
      exact ih h.2 i hi

/-! ## Range checks -/

/-- What `assert log(x) < n` asks of a valuation: the bound at `b`, and the range check's three
words after it. -/
def RcOk (rd : Reader) (σ : Val) (x b n : ℕ) : Prop :=
  σ (.n b) = rcBound n ∧ LoadHolds rd (σ (.n x)) 0 (σ (.n (b + 2))) ∧
    σ (.n b) = σ (.n x) * σ (.n (b + 1)) ∧ LoadHolds rd (σ (.n (b + 1))) 0 (σ (.n (b + 3)))

theorem holds_rcT (x b n : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (rcT x b n) next kret ↔ RcOk rd σ x b n ∧ next := by
  simp only [rcT, RcOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- The honest words of `assert log(g^e) < n`: the bound, then the complement and the two words the
memory holds (`rcLow`). -/
noncomputable def rcRun (rd : Reader) (e n : ℕ) : List E :=
  [rcBound n, (rcLow rd e n).1, (rcLow rd e n).2.1, (rcLow rd e n).2.2]

/-- **`assert log(x) < n` holds** at `x = g^e`, `e < n`, on a memory defined below `2^κ ≥ n`, at a
valuation holding the check's honest words from the value `b` on. -/
theorem rcOk_of_run {κ : ℕ} (hlow : LowDef κ rd) {x b n e : ℕ} (hn : n ≤ 2 ^ κ)
    (hn20 : n - 1 < 2 ^ 20) (he : e < n) (hx : σ (.n x) = gen ^ e)
    (h : RunIs σ b (rcRun rd e n)) : RcOk rd σ x b n := by
  obtain ⟨la, hk, lb⟩ := rc_complete_low hlow hn he
  have hb : σ (.n b) = rcBound n := h.head
  have h1 : σ (.n (b + 1)) = (rcLow rd e n).1 := h.get 1 rfl
  have h2 : σ (.n (b + 2)) = (rcLow rd e n).2.1 := h.get 2 rfl
  have h3 : σ (.n (b + 3)) = (rcLow rd e n).2.2 := h.get 3 rfl
  unfold RcOk
  rw [hx, hb, h1, h2, h3, gen_pow_eq_ofK, rcBound_eq_gen_pow hn20, gen_pow_eq_ofK]
  exact ⟨rfl, la, hk, lb⟩

/-- The same as a flat block. -/
theorem rcT_complete {κ : ℕ} (hlow : LowDef κ rd) {x b n e : ℕ} (hn : n ≤ 2 ^ κ)
    (hn20 : n - 1 < 2 ^ 20) (he : e < n) (hx : σ (.n x) = gen ^ e)
    (h : RunIs σ b (rcRun rd e n)) : AllOk C rd σ (rcT x b n) := by
  obtain ⟨hb', la, hk, lb⟩ := rcOk_of_run hlow hn hn20 he hx h
  simp only [rcT, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  exact ⟨hb', la, hk, lb⟩

/-! ## The root's pin -/

/-- The honest words of the pin of the root `r0`, `r1`, `r2`. -/
def pinRun (r0 r1 r2 : E) : List E :=
  [r0 * word 1 0 1 + r1 * word 0 1, word 1 0 1, r0 * word 1 0 1, word 0 1, r1 * word 0 1,
    r0 * word 1 0 1 + r1 * word 0 1, r2]

/-- **The root's pin holds** where the record holds the root's two scalars, at a valuation holding
the pin's honest words from the value `b` on. -/
theorem pinT_complete {lv r0 r1 r2 b : ℕ} {a0 a1 a2 : E} (h0 : σ (.n r0) = a0)
    (h1 : σ (.n r1) = a1) (h2 : σ (.n r2) = a2) (h : RunIs σ b (pinRun a0 a1 a2))
    (hLo : LoadHolds rd (σ (.n lv)) lvRootLo (a0 * y⁻¹ + a1 * y))
    (hHi : LoadHolds rd (σ (.n lv)) lvRootHi a2) : AllOk C rd σ (pinT lv r0 r1 r2 b) := by
  simp only [pinT, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  rw [h.head, h.get 1 rfl, h.get 2 rfl, h.get 3 rfl, h.get 4 rfl, h.get 5 rfl, h.get 6 rfl, h0,
    h1, h2]
  exact ⟨by rw [word_y_inv, word_y]; exact hLo, rfl, rfl, rfl, rfl, rfl, e_add_self _, hHi,
    e_add_self _⟩

/-! ## Dispatches -/

/-- **A dispatch on `g^k` holds where its arm `k` does.** -/
theorem dispatch_of {x : V} {fs : List FnId} {args rets : List V} {k : ℕ} (hk : k < fs.length)
    (hx : σ x = gen ^ k) (hc : C (fs.getD k 0) (args.map σ) (rets.map σ)) :
    StmtOk C rd σ (.dispatch x fs args rets) :=
  ⟨k, hk, by rw [hx, gen_pow_eq_ofK], by rw [← List.getD_eq_getElem fs 0 hk]; exact hc⟩

/-! ## The query grind -/

/-- The inline query grind's own honest values on the lane `pow` and the table `tabs`, from its
first one on. -/
noncomputable def gcRun (rd : Reader) (pow tabs : E) : List E :=
  (List.range (gcLen queryGrind - 2)).map fun i ↦ gcVals rd queryGrind pow tabs (i + 2)

/-- A valuation holding the grind's run from the value `o` holds its honest values. -/
theorem gcVals_of_run {o : ℕ} {pow tabs : E} (h : RunIs σ o (gcRun rd pow tabs)) {k : ℕ}
    (h2 : 2 ≤ k) (hk : k < gcLen queryGrind) :
    σ (.n (o + k - 2)) = gcVals rd queryGrind pow tabs k := by
  have hi : k - 2 < gcLen queryGrind - 2 := by omega
  have hr := h (k - 2) (by rw [gcRun, List.length_map, List.length_range]; exact hi)
  rw [show o + (k - 2) = o + k - 2 by omega] at hr
  rw [hr, gcRun, List.getD_map_range _ hi, Nat.sub_add_cancel h2]

/-- **The inline query grind holds** on a memory defined below `2^κ`, `8 ≤ κ`, holding the window
table: at a lane of `K` whose low `QUERY_GRIND_BITS` bits are zero, on a valuation holding the
grind's honest values (`gcVals`) from the value `o` on. -/
theorem queryGrind_complete {κ : ℕ} (hκ : 8 ≤ κ) (hlow : LowDef κ rd) {o : ℕ} {w tabs : V}
    {pow tb : E} (hw : σ w = pow) (htb : σ tabs = tb) (ht : WinTabs rd tb) (hpk : IsInK pow)
    (hpow : (pow.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hσ : ∀ k, 2 ≤ k → k < gcLen queryGrind →
      σ (.n (o + k - 2)) = gcVals rd queryGrind pow tb k) :
    AllOk C rd σ (gcInlineT queryGrind o w tabs) := by
  refine ((holdsList_flat _ (gcInlineT_flat _ _ _ _) True (fun _ ↦ True)).mp ?_).1
  refine gcInline_complete_of (gcRc_of_lowDef hκ hlow) (by decide) (by rw [htb]; exact ht)
    (by rw [hw]; exact hpk) (by rw [hw]; exact hpow) (fun k h2 hk ↦ ?_) trivial
  rw [hw, htb]
  exact hσ k h2 hk

/-- The inline query grind as a block before `next`. -/
theorem queryGrind_holds {κ : ℕ} (hκ : 8 ≤ κ) (hlow : LowDef κ rd) {o : ℕ} {w tabs : V}
    {pow tb : E} (hw : σ w = pow) (htb : σ tabs = tb) (ht : WinTabs rd tb) (hpk : IsInK pow)
    (hpow : (pow.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hσ : ∀ k, 2 ≤ k → k < gcLen queryGrind →
      σ (.n (o + k - 2)) = gcVals rd queryGrind pow tb k)
    {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList C rd σ (gcInlineT queryGrind o w tabs) next kret :=
  (holdsList_flat _ (gcInlineT_flat _ _ _ _) next kret).mpr
    ⟨queryGrind_complete hκ hlow hw htb ht hpk hpow hσ, hn⟩

/-! ## The sponge's permutations -/

/-- **A sponge permutation's atom holds** at a valuation whose thirteen read values hold the rate
of the waiting scalars and the capacity of `S`, and whose output run holds the next state's
cells. -/
theorem permA_holds_of {ins outs : List V} (hi : ins.length = 13) (ho : outs.length = 13) {z : ℕ}
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) {S : KeccakState} {pend : List (E × ℕ)}
    (hin : ins.map σ = rateOf pend ++ capOf S) (hrun : RunOf σ outs (⟨S, pend⟩ : Fs).perm) :
    (Atom.keccak (ins ++ zeroSlots z) outs fsFlags).Holds rd σ := by
  refine (holds_keccak_permA hi ho hz).mpr ⟨fun k ↦ ?_, fun c ↦ ?_⟩
  · have hmem : σ (ins[k.val]'(by omega)) ∈ ins.map σ :=
      List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    rw [hin] at hmem
    rcases List.mem_append.mp hmem with h | h
    · exact Whir.rateOf_limb2 pend _ h
    · exact Whir.capOf_limb2 S _ h
  · rw [hin, permOf_carried]
    have := hrun c.val c.isLt
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      at this

/-- **The address of a permutation's output run holds** at a pointer the memory holds as a run of
the state the run's values hold. -/
theorem addrT_holds_of {b o : ℕ} {S : KeccakState} {p : E} (hb : σ (.n b) = p)
    (hst : StateAt rd p S) (hrun : RunOf σ (vRun o 13) S) :
    (Atom.frameAddr (.n b) (vRun o 13)).Holds rd σ := by
  refine ⟨by rw [hb]; exact hst.1, fun k hk w hw ↦ ?_⟩
  rw [hb] at hw
  have hk13 : k < 13 := by simpa using hk
  rw [hst.2 k hk13 w ⟨hst.1, hw⟩, getElem_vRun]
  have hr := hrun k hk13
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
    getElem_vRun, eq_comm] at hr

/-- A run of values holding a state's thirteen cells in order. -/
theorem runOf_of_cells {o : ℕ} {S : KeccakState}
    (h : ∀ k (hk : k < 13), σ (.n (o + k)) = cellsOfState S false ⟨k, hk⟩) :
    RunOf σ (vRun o 13) S := fun k hk ↦ by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
    getElem_vRun]
  exact h k hk

/-- The same from the run of the state's cells. -/
theorem runOf_of_run {o : ℕ} {S : KeccakState} (h : RunIs σ o (cellsList S)) :
    RunOf σ (vRun o 13) S :=
  runOf_of_cells fun k hk ↦ by
    rw [h k hk]
    interval_cases k <;> rfl

/-- **A sponge permutation's atom holds** at a valuation whose eight rate values hold the rate of
the waiting scalars, whose capacity run holds the capacity of `S` and whose output run the next
state's cells. -/
theorem permA_holds_runs {rate : List V} (hr : rate.length = 8) {c o z : ℕ}
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) {S : KeccakState} {pend : List (E × ℕ)}
    (hrate : rate.map σ = rateOf pend) (hcap : RunIs σ c (capOf S))
    (hout : RunIs σ o (cellsList (⟨S, pend⟩ : Fs).perm)) :
    (Atom.keccak ((rate ++ vRun c 5) ++ zeroSlots z) (vRun o 13) fsFlags).Holds rd σ := by
  refine permA_holds_of (by simp [hr]) (by simp) hz ?_ (runOf_of_run hout)
  rw [List.map_append, hrate]
  exact congrArg (rateOf pend ++ ·) hcap.map_vRun

/-- **The five loads through a pointer hold** at a valuation holding the capacity of the state the
memory holds there. -/
theorem stLoadOk_of {p : V} {b : ℕ} {ptr : E} {S : KeccakState} (hp : σ p = ptr)
    (hptr : PtrAt rd ptr S) (h : RunIs σ b (capOf S)) : StLoadOk rd σ p b := fun j hj ↦ by
  rw [hp, h j hj]
  exact hptr j hj

/-- The honest values of `fsNextT` and `fsNonceT` on the word `x`: the word, then `fs_pack`'s. -/
def packRun (x : E) (t : ℕ) : List E := x :: (List.range 8).map (fsPackVals x t)

theorem fsPackOk_of_run {b t : ℕ} {x : E} (h : RunIs σ b (packRun x t)) :
    FsPackOk σ (.n b) (b + 1) t := by
  have hx : σ (.n b) = x := h.head
  refine fsPackOk_of_vals fun i hi ↦ ?_
  have hr := h (i + 1) (by
    rw [packRun, List.length_cons, List.length_map, List.length_range]; omega)
  rw [Nat.add_assoc, Nat.add_comm 1 i, hr, hx, packRun, List.getD_cons_succ]
  exact List.getD_map_range _ hi

/-- The two rate cells of a packed word. -/
theorem packRun_cells {b t : ℕ} {x : E} (h : RunIs σ b (packRun x t)) :
    σ (.n (b + 6)) = (Keccak.scalarCells x t).1 ∧ σ (.n (b + 8)) = (Keccak.scalarCells x t).2 :=
  ⟨h.get 6 rfl, h.get 8 rfl⟩

/-- The honest values of `fsNextCellT` on the word `x`: the word, its copy and its tag's cell. -/
def cellRun (x : E) (t : ℕ) : List E := [x, x, word 0 t]

theorem fsPackCellOk_of_run {b t : ℕ} {x : E} (h : RunIs σ b (cellRun x t)) :
    FsPackCellOk σ (.n b) (b + 1) t :=
  ⟨(h.get 1 rfl).trans h.head.symm, h.get 2 rfl⟩

/-- The two rate cells of a word whose top limb is zero. -/
theorem cellRun_cells {b t : ℕ} {x : E} (h : RunIs σ b (cellRun x t)) (hz : x.limb 2 = 0) :
    σ (.n (b + 1)) = (Keccak.scalarCells x t).1 ∧ σ (.n (b + 2)) = (Keccak.scalarCells x t).2 := by
  have hx : σ (.n b) = x := h.head
  have e := fsPackCellT_cells (fsPackCellOk_of_run h) (by rw [hx]; exact hz)
  rw [hx] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- The honest values of `padRunT`: the padding byte, then four zeros. -/
def padRun : List E := [keccakPadValue, 0, 0, 0, 0]

theorem padRunOk_of_run {b : ℕ} (h : RunIs σ b padRun) : PadRunOk σ b :=
  ⟨h.head, h.get 1 rfl, h.get 2 rfl, h.get 3 rfl, h.get 4 rfl⟩

/-- The honest values of `challengeT` on a permutation's output state. -/
def challengeRun (S : KeccakState) : List E :=
  [word 0 0 1, word 0 0 1 * cellsOfState S false 1, Compile.challengeOf S]

/-- **A challenge's three values hold** at a valuation holding the state's run from `o` and the
challenge's from `b`. -/
theorem challengeOk_of_run {o b : ℕ} {S : KeccakState} (ho : RunIs σ o (cellsList S))
    (h : RunIs σ b (challengeRun S)) : ChallengeOk σ (.n o) (.n (o + 1)) b := by
  have h0 : σ (.n o) = cellsOfState S false 0 := ho.head
  have h1 : σ (.n (o + 1)) = cellsOfState S false 1 := ho.get 1 rfl
  have hb : σ (.n b) = word 0 0 1 := h.head
  have hb1 : σ (.n (b + 1)) = word 0 0 1 * cellsOfState S false 1 := h.get 1 rfl
  have hb2 : σ (.n (b + 2)) = Compile.challengeOf S := h.get 2 rfl
  refine ⟨hb, by rw [hb1, hb, h1], ?_⟩
  rw [hb2, h0, hb1, word_y_sq, Keccak.challengeOf_cells]

/-- The honest values of `challengeLanesT` on a permutation's output state. -/
def lanesRun (S : KeccakState) : List E :=
  (List.range 7).map (challengeLanesVals (cellsOfState S false 0) (cellsOfState S false 1))

/-- **The lanes' seven values hold** at a valuation holding the state's run from `o` and the
lanes' from `b`. -/
theorem challengeLanesOk_of_run {o b : ℕ} {S : KeccakState} (ho : RunIs σ o (cellsList S))
    (h : RunIs σ b (lanesRun S)) : ChallengeLanesOk σ (.n o) (.n (o + 1)) b := by
  have h0 : σ (.n o) = cellsOfState S false 0 := ho.head
  have h1 : σ (.n (o + 1)) = cellsOfState S false 1 := ho.get 1 rfl
  refine challengeLanesOk_of_vals (by rw [h1]; rfl) fun i hi ↦ ?_
  rw [h i (by rw [lanesRun, List.length_map, List.length_range]; exact hi), h0, h1, lanesRun]
  exact List.getD_map_range _ hi

/-! ## The squeezes -/

/-- **Every level's squeezes are below the level's range check.** -/
theorem levelSqueezes_lt_all : sizes.all (fun n ↦
    (List.range (levelCount n)).all fun i ↦
      decide (levelSqueezes n i < guest_const% LEAN_PCS_SQZ_CAP)) = true := by
  decide +kernel

/-- The squeezes the record stores, the count less two, pass the level's range check. -/
theorem levelSqueezes_lt {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelSqueezes n i - 2 < guest_const% LEAN_PCS_SQZ_CAP - 2 := by
  have h2 := levelSqueezes_two h16 h32 hi
  have h : levelSqueezes n i < guest_const% LEAN_PCS_SQZ_CAP :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelSqueezes_lt_all n
      (mem_sizes h16 h32)) i (List.mem_range.mpr hi))
  omega

end
end LeanVM.Guest.B1.LeanPcs

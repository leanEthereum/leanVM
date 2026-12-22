/-
  LeanVM.Guest.B1.Pcs.LevelPartsC

  What a leanPCS level's range checks, dispatches and inline grind ask of an honest valuation, for
  the level before the final one and the final one alike.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelParts
public import LeanVM.Guest.Memory.LowDef
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Whir.Commit
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.Pow
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# The parts a level and the final level share, completely

The converses of `pcs_level` and `pcs_final` build the body's honest valuation. Both bodies range
check what they dispatch on, dispatch on words `g^k`, and inline the query grind:

* `rcBound_eq`, `RcOk`, `holds_rcT`, **`rcOk_of_low`**, `rcT_complete`: a range check
  `assert log(x) < n` holds at `x = g^e`, `e < n`, on a memory defined below `2^κ ≥ n` (`LowDef`),
  at the honest words `rcLow`;
* `dispatch_of`: a dispatch on `g^k` holds where its arm `k` does;
* **`queryGrind_complete`**, `queryGrind_holds`: the inline query grind holds at the grind's
  honest values (`gcVals`) on a lane of `K` that passes the proof of work;
* `permA_holds_of`, `addrT_holds_of`, `runOf_of_cells`, `stLoadOk_of`, `challengeOk_of`: a sponge
  permutation's atom, the address of its output run, the loads of its capacity and its challenge,
  at a valuation holding the states' cells;
* `levelSqueezes_lt`: the squeezes the record stores pass the level's range check, one kernel
  check.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (queryGrind AllOk StmtOk allOk_cons allOk_nil holdsList_flat
  gcInlineT_flat)
open LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Range checks -/

/-- A range check's bound is `g^(n - 1)`. -/
theorem rcBound_eq {n : ℕ} (hn : n - 1 < 2 ^ 20) : rcBound n = ofK (addressOfIndex (n - 1)) := by
  rw [rcBound, word_eOfNat]
  show ofK (K.ofBits (Pow.gpowM (n - 1))) = _
  rw [Pow.ofBits_gpowM hn]

/-- What `assert log(x) < n` asks of a valuation: the bound at `b`, and the range check's three
words after it. -/
def RcOk (rd : Reader) (σ : Val) (x b n : ℕ) : Prop :=
  σ (.n b) = rcBound n ∧ LoadHolds rd (σ (.n x)) 0 (σ (.n (b + 2))) ∧
    σ (.n b) = σ (.n x) * σ (.n (b + 1)) ∧ LoadHolds rd (σ (.n (b + 1))) 0 (σ (.n (b + 3)))

theorem holds_rcT (x b n : ℕ) (next : Prop) (kret : List E → Prop) :
    Stmt.HoldsList C rd σ (rcT x b n) next kret ↔ RcOk rd σ x b n ∧ next := by
  simp only [rcT, RcOk, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_assoc]

/-- **`assert log(x) < n` holds** at `x = g^e`, `e < n`, on a memory defined below `2^κ ≥ n`: the
bound at the value `b`, then the complement and the two words the memory holds (`rcLow`). -/
theorem rcOk_of_low {κ : ℕ} (hlow : LowDef κ rd) {x b n e : ℕ} (hn : n ≤ 2 ^ κ)
    (hn20 : n - 1 < 2 ^ 20) (he : e < n) (hx : σ (.n x) = gen ^ e) (hb : σ (.n b) = rcBound n)
    (h1 : σ (.n (b + 1)) = (rcLow rd e n).1) (h2 : σ (.n (b + 2)) = (rcLow rd e n).2.1)
    (h3 : σ (.n (b + 3)) = (rcLow rd e n).2.2) : RcOk rd σ x b n := by
  obtain ⟨la, hk, lb⟩ := rc_complete_low hlow hn he
  unfold RcOk
  rw [hx, hb, h1, h2, h3, gen_pow_eq_ofK, rcBound_eq hn20]
  exact ⟨rfl, la, hk, lb⟩

/-- The same as a flat block. -/
theorem rcT_complete {κ : ℕ} (hlow : LowDef κ rd) {x b n e : ℕ} (hn : n ≤ 2 ^ κ)
    (hn20 : n - 1 < 2 ^ 20) (he : e < n) (hx : σ (.n x) = gen ^ e) (hb : σ (.n b) = rcBound n)
    (h1 : σ (.n (b + 1)) = (rcLow rd e n).1) (h2 : σ (.n (b + 2)) = (rcLow rd e n).2.1)
    (h3 : σ (.n (b + 3)) = (rcLow rd e n).2.2) : AllOk C rd σ (rcT x b n) := by
  obtain ⟨hb', la, hk, lb⟩ := rcOk_of_low hlow hn hn20 he hx hb h1 h2 h3
  simp only [rcT, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds]
  exact ⟨hb', la, hk, lb⟩

/-! ## Dispatches -/

/-- **A dispatch on `g^k` holds where its arm `k` does.** -/
theorem dispatch_of {x : V} {fs : List FnId} {args rets : List V} {k : ℕ} (hk : k < fs.length)
    (hx : σ x = gen ^ k) (hc : C (fs.getD k 0) (args.map σ) (rets.map σ)) :
    StmtOk C rd σ (.dispatch x fs args rets) :=
  ⟨k, hk, by rw [hx, gen_pow_eq_ofK], by rw [← List.getD_eq_getElem fs 0 hk]; exact hc⟩

/-! ## The query grind -/

/-- The inline query grind has `49` values of its own. -/
theorem gcLen_queryGrind : gcLen queryGrind = 51 := by decide

/-- **The inline query grind holds** on a memory defined below `2^κ`, `11 ≤ κ`, holding the window
table: at a lane of `K` whose low `QUERY_GRIND_BITS` bits are zero, on a valuation holding the
grind's honest values (`gcVals`) from the value `o` on. -/
theorem queryGrind_complete {κ : ℕ} (hκ : 11 ≤ κ) (hlow : LowDef κ rd) {o : ℕ} {w tabs : V}
    {pow tb : E} (hw : σ w = pow) (htb : σ tabs = tb) (ht : WinTabs rd tb) (hpk : IsInK pow)
    (hpow : (pow.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hσ : ∀ k, 2 ≤ k → k < 51 → σ (.n (o + k - 2)) = gcVals rd queryGrind pow tb k) :
    AllOk C rd σ (gcInlineT queryGrind o w tabs) := by
  refine ((holdsList_flat _ (gcInlineT_flat _ _ _ _) True (fun _ ↦ True)).mp ?_).1
  refine gcInline_complete_of (gcRc_of_lowDef hκ hlow) (by decide) (by rw [htb]; exact ht)
    (by rw [hw]; exact hpk) (by rw [hw]; exact hpow) (fun k h2 hk ↦ ?_) trivial
  rw [hw, htb]
  exact hσ k h2 (by rw [gcLen_queryGrind] at hk; exact hk)

/-- The inline query grind as a block before `next`. -/
theorem queryGrind_holds {κ : ℕ} (hκ : 11 ≤ κ) (hlow : LowDef κ rd) {o : ℕ} {w tabs : V}
    {pow tb : E} (hw : σ w = pow) (htb : σ tabs = tb) (ht : WinTabs rd tb) (hpk : IsInK pow)
    (hpow : (pow.limb 0).lane.toNat % 2 ^ queryGrind = 0)
    (hσ : ∀ k, 2 ≤ k → k < 51 → σ (.n (o + k - 2)) = gcVals rd queryGrind pow tb k)
    {next : Prop} (hn : next) {kret : List E → Prop} :
    Stmt.HoldsList C rd σ (gcInlineT queryGrind o w tabs) next kret := by
  refine gcInline_complete_of (gcRc_of_lowDef hκ hlow) (by decide) (by rw [htb]; exact ht)
    (by rw [hw]; exact hpk) (by rw [hw]; exact hpow) (fun k h2 hk ↦ ?_) hn
  rw [hw, htb]
  exact hσ k h2 (by rw [gcLen_queryGrind] at hk; exact hk)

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

/-- **The five loads through a pointer hold** at a valuation holding the capacity of the state the
memory holds there. -/
theorem stLoadOk_of {p : V} {b : ℕ} {ptr : E} {S : KeccakState} (hp : σ p = ptr)
    (hptr : PtrAt rd ptr S) (h : ∀ j < 5, σ (.n (b + j)) = (capOf S).getD j 0) :
    StLoadOk rd σ p b := fun j hj ↦ by
  rw [hp, h j hj]
  exact hptr j hj

/-- **A challenge's three values hold** at a valuation holding `y²`, its product with the state's
second cell, and the state's challenge. -/
theorem challengeOk_of {s0 s1 : V} {b : ℕ} {S : KeccakState}
    (h0 : σ s0 = cellsOfState S false 0) (h1 : σ s1 = cellsOfState S false 1)
    (hb : σ (.n b) = word 0 0 1) (hb1 : σ (.n (b + 1)) = word 0 0 1 * cellsOfState S false 1)
    (hb2 : σ (.n (b + 2)) = Compile.challengeOf S) : ChallengeOk σ s0 s1 b := by
  refine ⟨hb, by rw [hb1, hb, h1], ?_⟩
  rw [hb2, h0, hb1, word_y_sq, Keccak.challengeOf_cells]

/-! ## The squeezes -/

/-- **Every level's squeezes are below the level's range check.** -/
theorem levelSqueezes_lt_all : (List.range' 16 17).all (fun n ↦
    (List.range (levelCount n)).all fun i ↦
      decide (levelSqueezes n i < guest_const% PCS_SQZ_CAP)) = true := by
  decide +kernel

/-- The squeezes the record stores, the count less two, pass the level's range check. -/
theorem levelSqueezes_lt {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelSqueezes n i - 2 < guest_const% PCS_SQZ_CAP - 2 := by
  have h2 := levelSqueezes_two h16 h32 hi
  have h : levelSqueezes n i < guest_const% PCS_SQZ_CAP :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelSqueezes_lt_all n
      (List.mem_range'_1.mpr ⟨h16, by omega⟩)) i (List.mem_range.mpr hi))
  omega

end
end LeanVM.Guest.B1.Pcs

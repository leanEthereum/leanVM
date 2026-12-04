/-
  LeanVM.Guest.B1.Opening.QueriesPlacedL

  `opening_queries`' own words as layouts: its chain buffer; an honest query from the memory
  holding its windows, challenges, final coefficients, cap leaf and flag.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPlaced7
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Facts.MerkleLeaf

/-!
## `opening_queries`' start by kind: its chain buffer its own data, no `frameAddr`, no call.
-/

/-!
# The function's start by kind

`oqStartFlat s even`: the start's statements with level 0's branch taken (`oqEvenT` when `even`,
`oqOddT` otherwise), a flat list. `oqStart_ok`: its atoms by kind: its chain buffer
(`HeapBuf(g^(N+1))`, `allocDyn`), its loads (its odd first query's, its point and window pointer,
the chain's first word), no `frameAddr`; `oqStart_allocSz`, `oqStart_callS`: its one `HeapBuf`, no
call.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The function's start, level 0's branch taken: the even start when `even`, the odd query
otherwise. -/
def oqStartFlat (s : Oq) (even : Bool) : List Stmt :=
  if s.base = 1 then oqMainPre ⧺ (if even then oqEvenT else oqOddT s) ⧺ oqMainPost s else oqMainA s

/-- The loads of the function's own body: its odd first query's, its point `positions[0]`, its
window pointer `qptrs[0]`, the chain's first word. -/
def OqMainL (s : Oq) (even : Bool) (p : V) (off : ℕ) : Prop :=
  (s.base = 1 ∧ even = false ∧ OqQLoad s (.n oqMCoefs) (.n oqMHs) (.n 16) (oqCh s 17 true) p off) ∨
    (s.base = 1 ∧ even = false ∧ p = .n oqMPos ∧ off = 0) ∨
    (s.base = 1 ∧ even = false ∧ p = .n oqMQp ∧ off = 0) ∨ (p = .n 11 ∧ off = 0)

/-- The chain's `HeapBuf`. -/
def oqAlloc : Atom := .hint (.allocDyn (.n 11) (.n 10))

theorem oqStart_ok (s : Oq) (even : Bool) :
    AtomsOk (fun a ↦ AtomKind (OqMainL s even) (fun _ _ ↦ False) a ∨ a = oqAlloc) (oqStartFlat s even) := by
  unfold oqStartFlat
  split
  · rename_i hb
    refine atomsOk_append (atomsOk_append ?_ ?_) ?_
    · exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inr rfl)
        (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) atomsOk_nil))))
    · split
      · exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          atomsOk_nil)
      · rename_i he
        have he' : even = false := by simpa using he
        refine atomsOk_append (atomsOk_append (atomsOk_cons (Or.inl (Or.inr (Or.inl ⟨hb, he', rfl, rfl⟩)))
          (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inl ⟨hb, he', rfl, rfl⟩)))) atomsOk_nil)) ?_)
          (atomsOk_cons (Or.inl trivial)
          (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) atomsOk_nil))
        exact (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _).mono fun a ha ↦
          Or.inl (AtomKind.mono (fun p off h ↦ Or.inl ⟨hb, he', h⟩) (fun p run h ↦ h) ha)
    · exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial)
        (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) atomsOk_nil))))
  · rename_i hb
    simp only [oqMainA, hb, ↓reduceIte]
    exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inr rfl)
      (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial)
      atomsOk_nil)))))))

theorem AtomsOk.load' {L : V → ℕ → Prop} {F : V → List V → Prop} {b : Atom}
    (hb : ∀ d p off, b ≠ .load d p off) {ss : List Stmt}
    (h : AtomsOk (fun a ↦ AtomKind L F a ∨ a = b) ss) {q : V × ℕ}
    (hq : q ∈ ss.filterMap stmtLoad?) : L q.1 q.2 := by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hq
  rcases h x hx with ⟨a, rfl, ha | rfl⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | load d p off =>
      simp only [stmtLoad?, Option.some.injEq] at he
      subst he; exact ha
    | _ => simp [stmtLoad?] at he
  · cases a with
    | load d p off => exact absurd rfl (hb d p off)
    | _ => simp [stmtLoad?] at he
  · simp [stmtLoad?] at he
  · simp [stmtLoad?] at he

theorem AtomsOk.addrS' {L : V → ℕ → Prop} {b : Atom} (hb : ∀ p run, b ≠ .frameAddr p run)
    {ss : List Stmt} (h : AtomsOk (fun a ↦ AtomKind L (fun _ _ ↦ False) a ∨ a = b) ss) :
    ss.filterMap Stmt.addrS = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases h x hx with ⟨a, rfl, ha | rfl⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | frameAddr p run => exact ha.elim
    | _ => rfl
  · cases a with
    | frameAddr p run => exact absurd rfl (hb p run)
    | _ => rfl
  · rfl
  · rfl

theorem oqStart_allocSz (s : Oq) (even : Bool) :
    (oqStartFlat s even).filterMap Stmt.allocSz = [(.n 11, .inr (.n 10))] := by
  unfold oqStartFlat
  split
  · have h2 : (if even then oqEvenT else oqOddT s).filterMap Stmt.allocSz = [] := by
      split
      · rfl
      · unfold oqOddT
        rw [List.filterMap_append, List.filterMap_append,
          AtomsOk.allocSz (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _)]
        rfl
    rw [List.filterMap_append, List.filterMap_append, h2]
    rfl
  · rename_i hb
    simp only [oqMainA, hb, ↓reduceIte]
    rfl

/-- The function's start calls nothing. -/
theorem oqStart_callS (s : Oq) (even : Bool) : (oqStartFlat s even).filterMap Stmt.callS = [] := by
  unfold oqStartFlat
  split
  · rename_i hb
    refine callS_flat (flat_append (flat_append (flat_of_atoms oqMainPre_atoms) ?_)
      (flat_of_atoms (oqMainPost_atoms s)))
    split
    · exact flat_of_atoms oqEvenT_atoms
    · exact oqOddT_flat s
  · rename_i hb
    exact callS_flat (oqMainA_flat hb)

end
end LeanVM.Guest.B1

/-!
## `opening_queries`' body in pieces: its start, its loop's call, its end.
-/

/-!
# The function's body in pieces

`oqMainT_eq`: the body is its start (`oqMainA`), the loop's call (`oqCallArgs`), its end
(`oqMainEnd`: the chain's end read, or `0` at the final level) and its return (`oqMainRet`).
`oqMainRest`: the end's honest values. `fn_loop_main`: the function is no loop.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem fn_loop_main {P : Program} {s : Oq} {name loop : FnId} {fm : Fn}
    (hfm : P.find? name = some fm) (hbm : fm.body = oqMainT s loop) :
    P.loop name = false := by
  rw [Program.loop_of_find? hfm, Fn.loop, hbm]
  unfold oqMainT
  by_cases hf : s.final = 1 <;> simp [hf]

/-- The loop's call's arguments: its start and guard, the positions and windows (at level 0
moved past the odd query), the caller's pointers, the chain, `λ⁻¹`. -/
def oqCallArgs (s : Oq) : List V :=
  [.n (oqMK s + 2), .n oqMN, .n (if s.base = 1 then oqMK s - 2 else oqMPos),
    .n (if s.base = 1 then oqMK s - 1 else oqMQp), .n oqMCap, .n oqMFlags, .n oqMCoefs, .n oqMHs, .n 11,
    .n oqMLamInv]

/-- The function's tail after its loop: the chain's end read and returned, or (final level) `0`. -/
def oqMainEnd (s : Oq) (k : ℕ) : List Stmt :=
  if s.final = 1 then [.atom (.const (.n (k + 3)) (word 0 0))]
  else [.atom (.mul (.n (k + 3)) (.n 11) (.n oqMN)), .atom (.load (.n (k + 4)) (.n (k + 3)) 0),
    .atom (.copy (.n (k + 5)) (.n (k + 4)))]

/-- The function's returned value. -/
def oqMainRet (s : Oq) (k : ℕ) : ℕ := if s.final = 1 then k + 3 else k + 5

/-- The function's values after `1, 1 + nG, 1`: `0`, or the chain's end's pointer and value. -/
def oqMainRest (s : Oq) (ch nG hN : E) : List E :=
  if s.final = 1 then [word 0 0] else [ch * nG, hN, hN]

theorem oqMainT_eq (s : Oq) (loop : FnId) :
    oqMainT s loop = oqMainA s ++ (.callIf (.n (oqMK s + 1)) loop (oqCallArgs s) ::
      (oqMainEnd s (oqMK s) ⧺ [.ret [.n (oqMainRet s (oqMK s))]])) := by
  unfold oqMainT oqMainEnd oqMainRet oqCallArgs
  by_cases hf : s.final = 1 <;> simp [hf]

theorem oqMainEnd_atoms (s : Oq) (k : ℕ) : AllAtoms (oqMainEnd s k) := by
  unfold oqMainEnd
  split
  · exact allAtoms_cons allAtoms_nil
  · exact allAtoms_cons (allAtoms_cons (allAtoms_cons allAtoms_nil))

theorem oqMainEnd_flatM (s : Oq) (k : ℕ) : (oqMainEnd s k).all Stmt.flatM = true := by
  unfold oqMainEnd; split <;> rfl

theorem oqMainEnd_allocSz (s : Oq) (k : ℕ) : (oqMainEnd s k).filterMap Stmt.allocSz = [] := by
  unfold oqMainEnd; split <;> rfl

theorem oqMainEnd_addrS (s : Oq) (k : ℕ) : (oqMainEnd s k).filterMap Stmt.addrS = [] := by
  unfold oqMainEnd; split <;> rfl

end
end LeanVM.Guest.B1

/-!
## The region `opening_queries`' loop reads, and when it is entered.
-/

/-!
# The loop's region

`oqLoopR`: the loop reads the caller's region and the chain buffer. `one_add_gen_pow`: the loop is
entered (`1 + g^N ≠ 0`) exactly when `N ≠ 0`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The region of the loop: the caller's and the chain buffer. -/
def oqLoopR (R : ℕ → Prop) (b n : ℕ) (i : ℕ) : Prop := R i ∨ (b ≤ i ∧ i < b + n)

theorem one_add_gen_pow {N : ℕ} (hN : N + 1 < ordG) : (1 + gen ^ N ≠ 0 ↔ N ≠ 0) := by
  constructor
  · intro h hN0
    subst hN0
    exact h (by rw [pow_zero]; exact e_add_self 1)
  · intro hN0 h
    have h' : gen ^ 0 = gen ^ N := by rw [pow_zero]; exact e_add_eq_zero_iff.mp h
    have := gen_pow_inj (a := 0) (b := N) (by decide) (lt_trans (Nat.lt_succ_self N) hN) h'
    omega

end
end LeanVM.Guest.B1

/-!
# The function's own words, as layouts

`oqChainVals`: the chain buffer's `N + 1` words `oqChain … i`, the function's only own words
(its queries' siblings are hinted into its frame cells). `qdOk_of_mem`: a memory
holding a query's windows, challenges, final coefficients, cap leaf and flag, with the opening's
static facts, gives the honest query `QD.Ok`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The chain buffer's words. -/
def oqChainVals (odd base : ℕ) (lamInv : E) (ds : ℕ → E) (N : ℕ) : List E :=
  (List.range (N + 1)).map (oqChain odd base lamInv ds)

/-- **An honest query from the memory holding its windows**, challenges, final coefficients, cap
leaf and flag (the cap and the flags offset to the cap's leaves). -/
theorem qdOk_of_mem {rd : Reader} {s : Oq} {cd b : ℕ} {emit : Bool} {pr : ℕ} {w : QW}
    {cap flags coefs hsp bpv : E} {rounds : List FoldRound} {hsv : List E} (hcd : 1 ≤ cd)
    (hrow : w.2.1.length = rowLen s.base s.folds) (hsl : w.2.2.length = s.pd)
    (hq : w.1 < 2 ^ (s.pd + cd))
    (hwin : ∀ i < qwN (s.pd + cd) cd, LoadHolds rd bpv i (gen ^ qwVal (s.pd + cd) cd w.1 i))
    (hc0 : LoadHolds rd cap (2 * (w.1 / 2 ^ s.pd))
      (digestHalves (climbD (merkleLeafDigest w.2.1) w.1 w.2.2)).1)
    (hc1 : LoadHolds rd cap (2 * (w.1 / 2 ^ s.pd) + 1)
      (digestHalves (climbD (merkleLeafDigest w.2.1) w.1 w.2.2)).2)
    (hfl : LoadHolds rd flags (w.1 / 2 ^ (s.pd + 1)) 1)
    (hR : RoundsAt rd coefs rounds) (hrl : rounds.length = s.folds)
    (hfin : s.final = 1 → WordsAt rd hsp hsv ∧ hsv.length = s.nHs ∧
      foldRow (lanesOf s.base w.2.1) (K.ofBits w.1) rounds =
        novelSum hsv (wsChain (s.vs.map K.ofBits) (eOfNat w.1)) s.nHs s.hsBits) :
    (oqQD s cd b emit pr bpv cap flags rounds hsv w).Ok rd coefs hsp :=
  ⟨hsl, hrow, ⟨hwin, hc0, hc1, hfl⟩, hcd, hq, hR, hrl, hfin⟩

end
end LeanVM.Guest.B1

/-
  LeanVM.Guest.B1.LeanPcs.Statement

  B1 for `lean_pcs_pack` and `lean_pcs_statement`: the statement of a list of claims' hashes.
-/

module

public import LeanVM.Guest.B1.LeanPcs.StatementRef
public import LeanVM.Guest.B1.LeanPcs.HashFns
import LeanVM.Guest.B1.Eq.RsEqRun
import LeanVM.Core.Lemmas
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.RefSeed
meta import LeanVM.Guest.B1.LeanPcs.StatementRef

/-!
# `lean_pcs_statement`, linked

`lean_pcs_pack`'s loop, `lean_pcs_pack` and `lean_pcs_statement` are each linked to their reference
function by one kernel evaluation of the link check, calls included, on maps computed when this
module is elaborated. `lean_pcs_statement_sound` reads the statement's three cells off the link.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for PkName
deriving instance Lean.ToExpr for PpName
deriving instance Lean.ToExpr for SnName

/-- The values a statement names. -/
partial def stmtVals : Stmt → List V
  | .atom a => a.vals
  | .ite c z n => c :: (z.flatMap stmtVals ++ n.flatMap stmtVals)
  | .match_ x arms => x :: arms.flatMap (·.flatMap stmtVals)
  | .call _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: (args ++ rets)
  | .ret vs => vs

/-- `pk_map%`: the map of `lean_pcs_pack`'s loop and `pkRef`, as a literal. -/
syntax (name := pkMapStx) "pk_map%" : term

/-- `pp_map%`: the map of `lean_pcs_pack`'s core function and `ppRef`, as a literal. -/
syntax (name := ppMapStx) "pp_map%" : term

/-- `sn_map%`: the map of `lean_pcs_statement`'s core function and `snRef`, as a literal. -/
syntax (name := snMapStx) "sn_map%" : term

open Lean Elab Term in
def elabPkMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "lean_pcs_pack_loop0") "core")
  return Ref.Elab.mapE (infer f (pkRef 0 fun _ _ _ => True))

open Lean Elab Term in
def elabPpMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "lean_pcs_pack") "core")
  return Ref.Elab.mapE (infer f (ppRef 0 fun _ _ _ => True))

/-- The values a constant is set to and then copied from, with the constant and the value it is
copied to: `GEN ** k` in an arm of a `match`, which the compiler sets in a temporary. -/
def tempCopies : List Stmt → List (V × LeanVM.Parameters.E × V)
  | .atom (.const t c) :: .atom (.copy d s) :: rest =>
      bif t.idx == s.idx then (t, c, d) ::
          tempCopies rest else tempCopies (.atom (.copy d s) :: rest)
  | _ :: rest => tempCopies rest
  | [] => []

/-- **`lean_pcs_statement`'s map**, by three walks of the inference. The arm's selector `rsel`
(`ksel / periods ^ LEAN_PCS_PERIOD`), the message buffer's pointer and the limb `split_limbs` hints
are read before the statements that name them, so each later walk starts from the entries of the one
before, up to the buffer's pointer, then up to the limb. In the first arm of the `match`, the name
of a word set through a temporary goes to the value copied to (`tempCopies`), and the temporary
keeps its constant. Unverified: the kernel checks the map. -/
def snMapOf (f : Fn) : Map SnName :=
  let hints := f.body.zipIdx.filterMap fun (s, i) => match s with
    | .atom (.hint _) => some i
    | _ => none
  let valAt (k : Nat) : Nat :=
    ((f.body.take k).flatMap stmtVals).foldl (fun m (v : V) => max m (v.idx + 1)) 0
  let msg := valAt (hints.getD 1 0)
  let lo := valAt (hints.getLast?.getD 0)
  let r := snRef 0 0 (fun _ _ _ => True) fun _ _ _ => True
  let a0 := (⟨[], 0, 0⟩ : Acc SnName).names f.params (r.params.map .v)
  let w1 := (a0.stmts f.body r.body).1
  let w2 := ((w1.seed (msg + 1)).stmts f.body r.body).1
  let s := w2.seed (lo + 1)
  let s' : Acc SnName := ⟨s.rev.set (s.n - 1 - lo) (some (.v .lo, true)), s.n,
    s.used ||| 1 <<< Coded.code SnName.lo⟩
  let es := (s'.stmts f.body r.body).1.rev.reverse.map (·.getD (.const 0, false))
  let arm0 := (f.body.findSome? fun | .match_ _ (a :: _) => some a | _ => none).getD []
  Map.ofList ((tempCopies arm0).foldl (fun es (t, c, d) =>
    (es.set d.idx ((es.getD t.idx (.const 0, false)).1, true)).set t.idx (.const c, false)) es)

open Lean Elab Term in
def elabSnMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn "lean_pcs_statement") "core")
  return Ref.Elab.mapE (snMapOf f)

end

attribute [local term_elab pkMapStx] elabPkMap
attribute [local term_elab ppMapStx] elabPpMap
attribute [local term_elab snMapStx] elabSnMap

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open _root_.LeanPcs (h40 tag32 digestOfBytes)

@[expose] public section

/-! ## The links -/

/-- `lean_pcs_pack`'s loop's map, computed at elaboration. -/
noncomputable def pkMap : Map PkName := pk_map%

/-- **`lean_pcs_pack`'s loop is linked to `pkRef`**, its call included. -/
theorem pk_linked : pkMap.checkC Fn.«lean_pcs_pack_loop0».core
    (pkRef fn_idx% «lean_pcs_pack_loop0» fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_pack_loop0») =
      true := by
  decide +kernel

/-- `lean_pcs_pack`'s map, computed at elaboration. -/
noncomputable def ppMap : Map PpName := pp_map%

/-- **`lean_pcs_pack`'s core function is linked to `ppRef`**, its call included. -/
theorem pp_linked : ppMap.checkC Fn.«lean_pcs_pack».core
    (ppRef fn_idx% «lean_pcs_pack_loop0» fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_pack_loop0») =
      true := by
  decide +kernel

/-- `lean_pcs_statement`'s map, computed at elaboration. -/
noncomputable def snMap : Map SnName := sn_map%

/-- **`lean_pcs_statement`'s core function is linked to `snRef`**, its calls included. -/
theorem sn_linked : snMap.checkC Fn.«lean_pcs_statement».core
    (snRef fn_idx% «lean_pcs_pack» fn_idx% «lean_pcs_shake»
      (fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_pack»)
      fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_shake») = true := by
  decide +kernel

/-! ## `lean_pcs_pack` -/

/-- **`lean_pcs_pack`'s core IR is its meaning.** -/
theorem lean_pcs_pack_iff (rd : Reader) (lanes cells ng : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_pack» [lanes, cells, ng] rets ↔
      PackM rd [lanes, cells, ng] rets := by
  have hloop : (IsInK (1 + ng) ∧
      (1 + ng ≠ 0 → coreProgram.Rel rd fn_idx% «lean_pcs_pack_loop0» [1, ng, cells, lanes] [])) ↔
        ∃ m < ordG, ng = gen ^ m ∧ ∀ j < m, PackWordAt rd lanes cells (gen ^ j) :=
    guarded_loop_rel_iff (B := fun x => PackWordAt rd lanes cells x)
      (fun d x h => (pkRef_semC _ _ x ng cells lanes).mp
        ((Map.checkC_semC_iff pk_linked _ _).mp
          ((relN_succ_iff find% «lean_pcs_pack_loop0» d _ _).mp h)))
      (fun x hB hK hnext => (rel_iff_sem find% «lean_pcs_pack_loop0» _ _).mpr
        ((Map.checkC_semC_iff pk_linked _ _).mpr
          ((pkRef_semC _ _ x ng cells lanes).mpr ⟨hB, hK, hnext⟩)))
  refine ((rel_iff_sem find% «lean_pcs_pack» _ _).trans (Map.checkC_sem_iff pp_linked _ _
    ⟨⟨trivial, fun _ _ => Iff.rfl, trivial⟩, trivial⟩)).trans ((ppRef_sem _ _ _ _ _ _).trans ?_)
  rw [PackM, hloop]

/-! ## `lean_pcs_statement` -/

/-- `snRef`'s calls name their callees' relations. -/
theorem sn_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd
    (snRef fn_idx% «lean_pcs_pack» fn_idx% «lean_pcs_shake»
      (fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_pack»)
      fun rd => coreProgram.Rel rd fn_idx% «lean_pcs_shake»).body := by
  refine ⟨trivial, trivial, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial,
    fun _ _ => Iff.rfl, ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, fun _ _ => Iff.rfl, trivial,
    trivial, trivial, trivial, trivial⟩
  exact Cmd.callsOkArms_of_noCallsArms _ (by decide +kernel)

/-- **`lean_pcs_statement`'s core IR is its meaning**: it returns nothing, and `StatementAt` holds
at some arm `r` and some hinted word. -/
theorem lean_pcs_statement_iff (rd : Reader) (hl out ksel tabs : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_statement» [hl, out, ksel, tabs] rets ↔
      rets = [] ∧ ∃ r < leanPcsPeriod, ∃ p, StatementAt (coreProgram.Rel rd fn_idx% «lean_pcs_pack»)
        (coreProgram.Rel rd fn_idx% «lean_pcs_shake») rd hl out ksel tabs r p :=
  ((rel_iff_sem find% «lean_pcs_statement» _ _).trans
    (Map.checkC_sem_iff sn_linked _ _ (sn_callsOk rd))).trans (snRef_sem _ _ _ _ _ _ _ _ _)

/-! ## The lanes and the message's cells in memory -/

variable {rd : Reader}

/-- **The hashes' lanes lie at `hl`** exactly when each hash lies at its place. -/
theorem hashesAt_iff : ∀ (hashes : List Bytes) (hl : E),
    (∀ c (hc : c < hashes.length), HashAt rd (hashPtr hl c) hashes[c]) ↔
      ReadsAt rd hl ((hashLanes hashes).map fun w => ofK (K.ofLane w))
  | [], hl => by
    simp only [List.length_nil, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, hashLanes,
      List.flatMap_nil, List.map_nil, true_iff]
    exact readsAt_nil _ _
  | x :: xs, hl => by
    have hstep : ∀ c, hashPtr (hl * gen ^ 5) c = hashPtr hl (c + 1) := fun c => by
      rw [hashPtr, hashPtr, mul_assoc, ← pow_add]
      congr 2
      ring
    have hlen : (digestLanes (digestOfBytes x)).length = 5 := by
      rw [digestLanes, List.length_map, Vector.length_toList]
    rw [hashLanes_words, List.flatMap_cons, readsAt_append, hlen, ← hashLanes_words,
      ← hashesAt_iff xs (hl * gen ^ 5)]
    constructor
    · intro h
      refine ⟨?_, fun c hc => ?_⟩
      · have := h 0 (by simp)
        rwa [hashPtr, Nat.mul_zero, pow_zero, mul_one] at this
      · rw [hstep]
        exact h (c + 1) (by simpa using hc)
    · rintro ⟨h0, hs⟩ c hc
      rcases c with _ | c
      · rw [hashPtr, Nat.mul_zero, pow_zero, mul_one]
        exact h0
      · rw [← hstep]
        exact hs c (by simpa using hc)

/-- A run of cells given by a function of the index. -/
theorem readsAt_range_map {p : E} {m : ℕ} {f : ℕ → E} :
    ReadsAt rd p ((List.range m).map f) ↔ ∀ j < m, LoadHolds rd p j (f j) := by
  simp only [ReadsAt, List.length_map, List.length_range, List.getElem_map, List.getElem_range]

/-- The cell after the whole cells: the last lane alone when the count is odd, else zero. -/
theorem pairCell_last (ls : List UInt64) (k : ℕ) (hl : ls.length = 5 * k) :
    pairCell ls (5 * k / 2) =
      if k % 2 = 1 then ofK (K.ofLane (ls.getD (5 * k - 1) 0)) else 0 := by
  have hz : ∀ i, ls.length ≤ i → K.ofLane (ls.getD i 0) = 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
    rfl
  by_cases hodd : k % 2 = 1
  · rw [ite_pos' hodd, pairCell, show 2 * (5 * k / 2) = 5 * k - 1 by omega,
      hz (5 * k - 1 + 1) (by omega), ofK_eq_ofLimbs]
  · rw [ite_neg' hodd, pairCell, hz _ (by omega), hz _ (by omega), zero_eq_ofLimbs]

/-- **The message's cells lie at `msg`** exactly when the tag's do, each pair of lanes is at its
cell after them, and the cell after the whole cells holds the last lane or zero. -/
theorem statementCells_reads (hashes : List Bytes) (msg : E) :
    ReadsAt rd msg (statementCells hashes) ↔
      ReadsAt rd msg statementTagCells ∧
        (∀ j < 5 * hashes.length / 2,
            LoadHolds rd (msg * gen ^ 2) j (pairCell (hashLanes hashes) j)) ∧
        LoadHolds rd (msg * gen ^ (5 * hashes.length / 2)) 2
          (if hashes.length % 2 = 1 then
            ofK (K.ofLane ((hashLanes hashes).getD (5 * hashes.length - 1) 0)) else 0) := by
  rw [statementCells, readsAt_append, show statementTagCells.length = 2 from rfl,
    readsAt_range_map, ← pairCell_last _ _ (length_hashLanes hashes)]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun j hj => h j (by omega), ?_⟩, fun h j hj => ?_⟩
  · have := h (5 * hashes.length / 2) (by omega)
    rwa [loadHolds_mul_gen_pow, Nat.add_comm, ← loadHolds_mul_gen_pow] at this
  · rcases Nat.lt_or_ge j (5 * hashes.length / 2) with hlt | hge
    · exact h.1 j hlt
    · obtain rfl : j = 5 * hashes.length / 2 := by omega
      have := h.2
      rwa [loadHolds_mul_gen_pow, Nat.add_comm, ← loadHolds_mul_gen_pow] at this

/-- **`lean_pcs_pack` and the cell after it, on the hashes' lanes**: they write the message's cells
after the tag's. -/
theorem statementAt_cells {hl msg : E} {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h255 : hashes.length ≤ leanPcsMaxClaims)
    (hLs : ReadsAt rd hl ((hashLanes hashes).map fun w => ofK (K.ofLane w)))
    (htag : ReadsAt rd msg statementTagCells) :
    (coreProgram.Rel rd fn_idx% «lean_pcs_pack»
          [hl, msg * gen ^ 2, gen ^ statementHalf hashes.length] [] ∧
        (if hashes.length % 2 = 1 then
          ∃ last, LoadHolds rd (hl * gen ^ (5 * (hashes.length - 1))) 4 last ∧
            LoadHolds rd (msg * gen ^ statementHalf hashes.length) 2 last
        else LoadHolds rd (msg * gen ^ statementHalf hashes.length) 2 0)) ↔
      ReadsAt rd msg (statementCells hashes) := by
  have hl5 := length_hashLanes hashes
  have hhalf : statementHalf hashes.length < 2 ^ 64 - 1 := by
    simp only [statementHalf, leanPcsMaxClaims] at *
    omega
  have hpack : coreProgram.Rel rd fn_idx% «lean_pcs_pack»
      [hl, msg * gen ^ 2, gen ^ statementHalf hashes.length] [] ↔
        ∀ j < 5 * hashes.length / 2,
          LoadHolds rd (msg * gen ^ 2) j (pairCell (hashLanes hashes) j) := by
    rw [lean_pcs_pack_iff, PackM]
    constructor
    · rintro ⟨-, m, hm, hpm, hall⟩ j hj
      obtain rfl : statementHalf hashes.length = m := gen_pow_inj hhalf hm hpm
      exact (packAt_iff hLs (by rw [hl5]; omega)).mp (hall j hj)
    · intro h
      exact ⟨rfl, _, hhalf, rfl,
        fun j hj => (packAt_iff hLs (by rw [hl5]; simp only [statementHalf] at hj; omega)).mpr
          (h j hj)⟩
  have hlast : (if hashes.length % 2 = 1 then
        ∃ last, LoadHolds rd (hl * gen ^ (5 * (hashes.length - 1))) 4 last ∧
          LoadHolds rd (msg * gen ^ statementHalf hashes.length) 2 last
      else LoadHolds rd (msg * gen ^ statementHalf hashes.length) 2 0) ↔
        LoadHolds rd (msg * gen ^ (5 * hashes.length / 2)) 2
          (if hashes.length % 2 = 1 then
            ofK (K.ofLane ((hashLanes hashes).getD (5 * hashes.length - 1) 0)) else 0) := by
    by_cases hodd : hashes.length % 2 = 1
    · have hlane : LoadHolds rd (hl * gen ^ (5 * (hashes.length - 1))) 4
          (ofK (K.ofLane ((hashLanes hashes).getD (5 * hashes.length - 1) 0))) := by
        have := hLs (5 * hashes.length - 1) (by rw [List.length_map, hl5]; omega)
        have e : 5 * hashes.length - 1 = 5 * (hashes.length - 1) + 4 := by omega
        rw [List.getElem_map, ← List.getD_eq_getElem _ 0, e, ← loadHolds_mul_gen_pow, ← e] at this
        exact this
      rw [ite_pos' hodd, ite_pos' hodd]
      exact ⟨fun ⟨last, h0, h1⟩ => loadHolds_unique h0 hlane ▸ h1, fun h => ⟨_, hlane, h⟩⟩
    · rw [ite_neg' hodd, ite_neg' hodd]
      rfl
  rw [statementCells_reads, hpack, hlast]
  exact ⟨fun h => ⟨htag, h⟩, fun h => h.2⟩

/-! ## The statement -/

/-- The shape of a statement's hash, on its message's cells: they hold the tag and the hashes,
and the count byte follows. -/
theorem statement_shape {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h255 : hashes.length ≤ leanPcsMaxClaims) (h40 : ∀ x ∈ hashes, x.length = 40) :
    ShakeShapeOk ((tag32 statementTag ++ hashes.flatten).length + 1)
        (statementWhole hashes.length / 2) (statementSel hashes.length) ∧
      (statementCells hashes).length =
        hashLast (statementWhole hashes.length / 2) (statementSel hashes.length) + 1 ∧
      (tag32 statementTag ++ hashes.flatten).length = 32 + 40 * hashes.length := by
  obtain ⟨hK, hKl, -⟩ := statementShape_ok h1 h255
  have hD : (tag32 statementTag ++ hashes.flatten).length = 32 + 40 * hashes.length := by
    rw [List.length_append, show (tag32 statementTag).length = 32 by decide +kernel,
      ← hashLanes_bytes h40, length_flatMap_wordBytes, length_hashLanes]
    ring
  exact ⟨by rw [hD]; exact hK, by rw [length_statementCells, hKl]; rfl, hD⟩

/-- **A range check on a memory image** at a bound of at most `256`: the word is `g^e`, `e < n`. -/
theorem rangeAt_sound (hr : GrindImage rd) {x : E} {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 256)
    (h : RangeAt rd x n) : ∃ e < n, x = gen ^ e := by
  obtain ⟨κ, h8, h32, L, rfl⟩ := hr
  obtain ⟨y, t1, t2, ha, hb, hc⟩ := h
  rw [snBound_eq (by omega), gen_pow_eq_ofK] at hb
  have hK : n ≤ 2 ^ κ := le_trans hn (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h8))
  obtain ⟨e, he, rfl⟩ := (rangeCheck_iff h32 L x h1 hK).mp ⟨y, t1, t2, ha, hb, hc⟩
  exact ⟨e, he, (gen_pow_eq_ofK e).symm⟩

/-- **The count's arm and periods**: on a memory image, the words of `StatementAt` at the arm `r`
are those of `k = LEAN_PCS_PERIOD · m + r + 1` claims, `k ≤ LEAN_PCS_MAX_CLAIMS`, the hinted word
`g^m`. -/
theorem statementAt_count (hr : GrindImage rd) {Rp Rk : List E → List E → Prop} {hl out ksel tabs p : E}
    {r : ℕ} (hrP : r < leanPcsPeriod) (h : StatementAt Rp Rk rd hl out ksel tabs r p) :
    ∃ m, leanPcsPeriod * m + r + 1 ≤ leanPcsMaxClaims ∧ p = gen ^ m ∧
      ksel = gen ^ (leanPcsPeriod * m + r) := by
  obtain ⟨hks, hps, hdiv, -⟩ := h
  obtain ⟨a, ha, rfl⟩ := rangeAt_sound hr (by decide) (by decide) hks
  obtain ⟨m, hm, rfl⟩ := rangeAt_sound hr (by decide) (by decide) hps
  rw [← pow_mul, ← pow_add] at hdiv
  have e := gen_pow_inj (by simp only [leanPcsMaxClaims] at ha; omega)
    (by simp only [leanPcsMaxClaims, leanPcsPeriod] at hm hrP ⊢; omega) hdiv
  refine ⟨m, ?_, rfl, by rw [e]; congr 1; ring⟩
  simp only [leanPcsMaxClaims, leanPcsPeriod] at ha hm hrP e ⊢
  omega

/-- **The arm `r` and `m` periods are the shape of `LEAN_PCS_PERIOD · m + r + 1` claims**: the
whole cells and the block pairs, as the body scales the arm's by `g^m`, the tail, the parity and the
offset. -/
theorem statement_arm_eq (r m : ℕ) :
    gen ^ statementHalf (r + 1) * (gen ^ m) ^ leanPcsPeriodCells =
        gen ^ statementHalf (leanPcsPeriod * m + r + 1) ∧
      gen ^ (statementWhole (r + 1) / 2) * (gen ^ m) ^ leanPcsPeriodPairs =
        gen ^ (statementWhole (leanPcsPeriod * m + r + 1) / 2) ∧
      statementSel (r + 1) = statementSel (leanPcsPeriod * m + r + 1) ∧
      (r + 1) % 2 = (leanPcsPeriod * m + r + 1) % 2 ∧
      statementOff (r + 1) = statementOff (leanPcsPeriod * m + r + 1) := by
  obtain ⟨ehalf, epairs, esel, eodd, eoff⟩ := statement_period (r + 1) m
  have ek : r + 1 + leanPcsPeriod * m = leanPcsPeriod * m + r + 1 := by omega
  rw [ek] at ehalf epairs esel eodd eoff
  refine ⟨?_, ?_, esel.symm, eodd.symm, eoff.symm⟩
  · rw [← pow_mul, ← pow_add, ehalf, Nat.mul_comm m]
  · rw [← pow_mul, ← pow_add, epairs, Nat.mul_comm m]

/-- **`lean_pcs_statement` writes the statement of the claims' hashes** (`StatementRole`): on a
memory image, a call on the window table returns nothing, `ksel = g^(k - 1)` for some
`1 ≤ k ≤ LEAN_PCS_MAX_CLAIMS`, and for `k` hashes of `40` bytes whose lanes lie at `hl`, the three
cells at `out` hold the tagged hash of the hashes and their count, then `8` zero bytes. -/
theorem lean_pcs_statement_sound {rd : Reader} (hr : GrindImage rd) :
    StatementRole rd (coreProgram.Rel rd) := by
  intro hl out ksel tabs rets h ht
  obtain ⟨hret, r, hrP, p, hat⟩ := (lean_pcs_statement_iff rd hl out ksel tabs rets).mp h
  obtain ⟨m, hmk, rfl, rfl⟩ := statementAt_count hr hrP hat
  refine ⟨hret, leanPcsPeriod * m + r + 1, by omega, hmk, rfl, fun hashes hlen hb40 hHat => ?_⟩
  have h1 : 1 ≤ hashes.length := by omega
  have h255 : hashes.length ≤ leanPcsMaxClaims := by omega
  obtain ⟨-, -, -, -, -, cnt, msg, hcnt, -, htag, hpk, hite, d0, d1, d2, hk', -, hout⟩ := hat
  -- the arm and `m` periods: the shape of the count's claims
  obtain ⟨ehalf, epairs, esel, eodd, eoff⟩ := statement_arm_eq r m
  rw [← hlen] at ehalf epairs esel eodd eoff
  rw [ehalf] at hpk hite
  rw [epairs, esel, eoff] at hk'
  rw [eodd] at hite
  -- the count's word, read in the window table
  have hkg : gen ^ (leanPcsPeriod * m + r) * gen = gen ^ hashes.length := by rw [hlen, ← pow_succ]
  rw [hkg] at hcnt
  have hwin := ht hashes.length
    (lt_of_le_of_lt h255 (by simp only [leanPcsMaxClaims, winTabBits]; norm_num))
  rw [← Nat.add_zero hashes.length, ← loadHolds_mul_gen_pow] at hwin
  rw [loadHolds_unique hcnt hwin, Nat.add_zero, ← word_eOfNat, statementPad_eq] at hk'
  -- the lanes and the message
  have hLs := (hashesAt_iff hashes hl).mp hHat
  have hlane : (gen ^ (leanPcsPeriod * m + r)) ^ 5 = gen ^ (5 * (hashes.length - 1)) := by
    rw [← pow_mul, hlen]
    congr 1
    omega
  rw [hlane] at hite
  have hcells := (statementAt_cells h1 h255 hLs htag).mp ⟨hpk, hite⟩
  obtain ⟨hok, hlc, hD⟩ := statement_shape h1 h255 hb40
  rw [statementPad, ← hD] at hk'
  have hkr := lean_pcs_shake_sponge_byte (lt_of_le_of_lt h255 (by decide)) hok hlc hcells
    (statement_holdsBytes hb40) (by rw [hD]; omega) hk'
  simp only [List.cons.injEq, and_true] at hkr
  obtain ⟨rfl, rfl, rfl⟩ := hkr
  rw [slotCells_eq, statementInput, ← List.append_assoc]
  exact hout

end
end LeanVM.Guest.B1.LeanPcs

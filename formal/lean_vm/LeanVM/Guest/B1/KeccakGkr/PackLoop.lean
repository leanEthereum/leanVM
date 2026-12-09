/-
  LeanVM.Guest.B1.KeccakGkr.PackLoop

  B1 of the pack rounds' loop helpers (`keccak_layer__L1_loop0` .. `keccak_layer__L0_loop1`, two per
  `keccak_layer` specialization): eight equality-mode rounds an iteration, then one an iteration,
  from one round record to the next.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.KernelLit
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.Lib
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The pack rounds' loops (`keccak_layer`)

`for xs in mul_range(1, step_g)` in `keccak_layer` is lowered to a helper of parameters
`[xs, step_g, rounds, prev_point, point, tabs]` (`fn% «keccak_layer__L1_loop0»`, `fn%
«keccak_layer__L0_loop0»`: the same body but for the self-call's name, `pack8T`). At `x = g^j` it
reads the record `rounds·x` (`RoundRec`: a token, a cursor, a claim), the eight coordinates `prev_point[8j ..]` (`prev_point·x⁸`), runs eight
equality-mode rounds (`eqRound`, a round each `packRoundT`), stores their challenges at `point[8j
..]` and writes the record `rounds·x·g` (`Pack8Step`). `for x1 in mul_range(1, rem_g)` (`fn%
«keccak_layer__L1_loop1»`, `fn% «keccak_layer__L0_loop1»`, `packRemT`, parameters `[x1, rem_g,
rounds, prev_point, tabs, point]`) runs one round an iteration on `rounds·g^⌊y/8⌋`,
`prev_point·g^(8⌊y/8⌋)`, `point·g^(8⌊y/8⌋)` (`PackRemStep`). Every grind of these rounds is of `0`
bits: `tabs` is passed along, never read.

`EqChainR`: rounds chained as the guest performs them, each permutation a `PermR`; on a table's
reader from a token naming the carried state, `packRunF` (`EqChainR.sound`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Rounds chained -/

/-- Rounds chained as the guest performs them: from the normalized claim `cl` and the token `t`,
the coordinates `rs` and messages `ms` give the challenges `chs` (each round's permutation over
its two words, `PermR`), the final claim `cl'` and token `t'`. -/
def EqChainR (rd : Reader) : List E → List (E × E) → E → E → List E → E → E → Prop
  | [], [], cl, t, chs, cl', t' => chs = [] ∧ cl' = cl ∧ t' = t
  | r :: rs, (g1, g2) :: ms, cl, t, chs, cl', t' =>
      ∃ (ch d t1 : E) (chs' : List E), PermR rd t (obsMsgs [g1, g2] dsObserve) ch d t1 ∧
        chs = ch :: chs' ∧ EqChainR rd rs ms (cl + (r + ch) * g1 + (r + ch * ch) * g2) t1 chs' cl' t'
  | _, _, _, _, _, _, _ => False

/-- A round of `packRunF` is `eqRound`. -/
theorem packRunF_cons (r g1 g2 v : E) (rs : List E) (ms : List (E × E)) (s : Fs) :
    packRunF (r :: rs) ((g1, g2) :: ms) v s =
      (((packRunF rs ms (eqRound s g1 g2 r v).2.1 (eqRound s g1 g2 r v).2.2).1.1,
        (eqRound s g1 g2 r v).1 ::
          (packRunF rs ms (eqRound s g1 g2 r v).2.1 (eqRound s g1 g2 r v).2.2).1.2),
        (packRunF rs ms (eqRound s g1 g2 r v).2.1 (eqRound s g1 g2 r v).2.2).2) := by
  have e : polyEval [v + r * sumE [g1, g2], g1, g2]
      (s.absorbAll [g1, g2] dsObserve).squeeze.1 = (eqRound s g1 g2 r v).2.1 := by
    simp only [eqRound, polyEval, sumE, List.foldl, List.foldr]
    ring
  simp only [packRunF]
  rw [e]
  rfl

/-- **A chain is `packRunF`** on a table's reader, from a token naming `S`. -/
theorem EqChainR.sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) :
    ∀ {rs : List E} {ms : List (E × E)} {cl t : E} {chs : List E} {cl' t' : E} {S : KeccakState},
      EqChainR rd rs ms cl t chs cl' t' → rd.TokenOf t S →
      ∃ S', packRunF rs ms cl ⟨S, []⟩ = ((cl', chs), ⟨S', []⟩) ∧ rd.TokenOf t' S'
  | [], [], _, _, _, _, _, S, h, ht => by
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨S, rfl, ht⟩
  | r :: rs, (g1, g2) :: ms, cl, t, chs, cl', t', S, h, ht => by
    obtain ⟨ch, d, t1, chs', hp, rfl, hc⟩ := h
    obtain ⟨h1, h2, h3⟩ := hp.absorbSqueeze hf hrows (by simp) ht
    obtain ⟨S', hrun, ht'⟩ := EqChainR.sound hf hrows hc h2
    refine ⟨S', ?_, ht'⟩
    have hq : (eqRound ⟨S, []⟩ g1 g2 r cl) = (ch, cl + (r + ch) * g1 + (r + ch * ch) * g2,
        ⟨((⟨S, []⟩ : Fs).absorbAll [g1, g2] dsObserve).squeeze.2.state, []⟩) := by
      simp only [eqRound, ← h1, Prod.mk.injEq, true_and]
      exact Fs.eq_of_pend h3
    rw [packRunF_cons, hq]
    simp only
    rw [hrun]
  | [], _ :: _, _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, _, _, _, _, h, _ => h.elim

theorem eqChainR_length : ∀ {rs : List E} {ms : List (E × E)} {cl t : E} {chs : List E}
    {cl' t' : E}, EqChainR rd rs ms cl t chs cl' t' →
    ms.length = rs.length ∧ chs.length = rs.length
  | [], [], _, _, _, _, _, h => by obtain ⟨rfl, -⟩ := h; simp
  | _ :: _, (_, _) :: _, _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, -, rfl, hc⟩ := h
    have := eqChainR_length hc
    simp [this.1, this.2]
  | [], _ :: _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, h => h.elim

/-! ## A round of the eight-round loop -/

/-- Round `q` reads its coordinate and two coefficients, squeezes the challenge continuing the
token `tok` (the zero cells `z`, `z + 1`) and stores the next normalized claim. -/
def packRoundT (pp cu pt : V) (q b c : ℕ) (pre : List Stmt) (z : ℕ) (tok cl : V) :
    List Stmt :=
  [.atom (.load (.n b) pp q)] ⧺ fsNextT cu (2 * q) (b + 1) ⧺ fsNextT cu (2 * q + 1) (b + 4) ⧺
    pre ⧺
  [permA (permIns 2 [.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6)] z) tok
    [.n c, .n (c + 1), .n (c + 2)]] ⧺
  [.atom (.load (.n c) pt q), .atom (.add (.n (c + 3)) (.n b) (.n c)),
    .atom (.mul (.n (c + 4)) (.n (c + 3)) (.n (b + 1))),
    .atom (.add (.n (c + 5)) cl (.n (c + 4))),
    .atom (.mul (.n (c + 6)) (.n c) (.n c)),
    .atom (.add (.n (c + 7)) (.n b) (.n (c + 6))),
    .atom (.mul (.n (c + 8)) (.n (c + 7)) (.n (b + 4))),
    .atom (.add (.n (c + 9)) (.n (c + 5)) (.n (c + 8)))]

theorem fsNextT_atoms (cu : V) (off b : ℕ) : AllAtoms (fsNextT cu off b) := by
  intro s hs
  simp only [fsNextT, fsPackT, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem fsNextT_facts {cu : V} {off b : ℕ} (H : ∀ a, Stmt.atom a ∈ fsNextT cu off b → a.Holds rd σ) :
    LoadHolds rd (σ cu) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve :=
  ((holds_fsNextT (C := fun _ _ _ ↦ True) cu off b True (fun _ ↦ False)).1
    ((holdsList_atoms (fsNextT_atoms cu off b) True _).2 ⟨H, trivial⟩)).1

/-- The message words of a permutation over two packed words and the zero cells. -/
theorem permIns2_obs {b z : ℕ} (p1 : FsPackOk σ (.n (b + 1)) (b + 2) dsObserve)
    (p2 : FsPackOk σ (.n (b + 4)) (b + 5) dsObserve) (hz0 : σ (.n z) = 0)
    (hz1 : σ (.n (z + 1)) = 0) :
    (permIns 2 [.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6)] z).map σ =
      obsMsgs [σ (.n (b + 1)), σ (.n (b + 4))] dsObserve := by
  simp only [permIns, List.take, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  rw [p1.1, p1.2, p2.1, p2.2, hz0, hz1]
  rfl

/-- **A round's facts**: the coordinate and the two words read, the permutation over them
continuing the token (its challenge stored at `pt[q]`), and the normalized claim after. -/
theorem packRound_facts {pp cu pt : V} {q b c : ℕ} {pre : List Stmt} {z : ℕ} {tok cl : V}
    (H : ∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre z tok cl → a.Holds rd σ)
    (hz0 : σ (.n z) = 0) (hz1 : σ (.n (z + 1)) = 0) :
    LoadHolds rd (σ pp) q (σ (.n b)) ∧ LoadHolds rd (σ cu) (2 * q) (σ (.n (b + 1))) ∧
      LoadHolds rd (σ cu) (2 * q + 1) (σ (.n (b + 4))) ∧ LoadHolds rd (σ pt) q (σ (.n c)) ∧
      PermR rd (σ tok) (obsMsgs [σ (.n (b + 1)), σ (.n (b + 4))] dsObserve) (σ (.n c))
        (σ (.n (c + 1))) (σ (.n (c + 2))) ∧
      σ (.n (c + 9)) = σ cl + (σ (.n b) + σ (.n c)) * σ (.n (b + 1)) +
        (σ (.n b) + σ (.n c) * σ (.n c)) * σ (.n (b + 4)) := by
  have m1 : ∀ a, Stmt.atom a ∈ fsNextT cu (2 * q) (b + 1) → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ha)))))
  have m2 : ∀ a, Stmt.atom a ∈ fsNextT cu (2 * q + 1) (b + 4) → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr ha))))
  have hk := H (.keccak (permIns 2 [.n (b + 2), .n (b + 3), .n (b + 5), .n (b + 6)] z) tok
    [.n c, .n (c + 1), .n (c + 2)] 0 fsFlags) (by simp [packRoundT, permA])
  have l0 : LoadHolds rd (σ pp) q (σ (.n b)) := H (.load (.n b) pp q) (by simp [packRoundT])
  obtain ⟨l1, p1⟩ := fsNextT_facts m1
  obtain ⟨l2, p2⟩ := fsNextT_facts m2
  have l3 : LoadHolds rd (σ pt) q (σ (.n c)) := H (.load (.n c) pt q) (by simp [packRoundT])
  have e14 : σ (.n (c + 3)) = σ (.n b) + σ (.n c) := H (.add (.n (c + 3)) (.n b) (.n c)) (by simp [packRoundT])
  have e17 : σ (.n (c + 4)) = σ (.n (c + 3)) * σ (.n (b + 1)) := H (.mul (.n (c + 4)) (.n (c + 3)) (.n (b + 1))) (by simp [packRoundT])
  have e18 : σ (.n (c + 5)) = σ cl + σ (.n (c + 4)) := H (.add (.n (c + 5)) cl (.n (c + 4))) (by simp [packRoundT])
  have e19 : σ (.n (c + 6)) = σ (.n c) * σ (.n c) := H (.mul (.n (c + 6)) (.n c) (.n c)) (by simp [packRoundT])
  have e20 : σ (.n (c + 7)) = σ (.n b) + σ (.n (c + 6)) := H (.add (.n (c + 7)) (.n b) (.n (c + 6))) (by simp [packRoundT])
  have e21 : σ (.n (c + 8)) = σ (.n (c + 7)) * σ (.n (b + 4)) := H (.mul (.n (c + 8)) (.n (c + 7)) (.n (b + 4))) (by simp [packRoundT])
  have e22 : σ (.n (c + 9)) = σ (.n (c + 5)) + σ (.n (c + 8)) := H (.add (.n (c + 9)) (.n (c + 5)) (.n (c + 8))) (by simp [packRoundT])
  have hm := permIns2_obs (b := b) (z := z) (by simpa [Nat.add_assoc] using p1)
    (by simpa [Nat.add_assoc] using p2) hz0 hz1
  refine ⟨l0, l1, l2, l3, ?_, ?_⟩
  · rw [← hm]
    exact hk.2.2
  · rw [e22, e21, e20, e19, e18, e17, e14]

/-! ## The eight-round loop -/

/-- Round `q`'s permutation outputs. -/
def pkC (q : ℕ) : ℕ := 28 + 17 * q

/-- Round `q`'s first value. -/
def pkB (q : ℕ) : ℕ := if q = 0 then 18 else 21 + 17 * q

/-- The token round `q` continues. -/
def pkTok (q : ℕ) : ℕ := if q = 0 then 15 else pkC (q - 1) + 2

/-- The claim round `q` reads. -/
def pkCl (q : ℕ) : ℕ := if q = 0 then 17 else pkC (q - 1) + 9

/-- The padding run round `0` sets. -/
def pkPre (q : ℕ) : List Stmt := if q = 0 then padRunT 25 else []

/-- Round `q` of the eight-round loop: the coordinates at `pp` (value `10`), the cursor (`16`),
the challenges at `pt` (`14`), the zeros `26`, `27`. -/
def pkRound (q : ℕ) : List Stmt :=
  packRoundT (.n 10) (.n 16) (.n 14) q (pkB q) (pkC q) (pkPre q) 26 (.n (pkTok q)) (.n (pkCl q))

/-- The loop body's head (parameters `[xs, step_g, rounds, prev_point, point, tabs]`):
`rd = rounds·x` (`6`), `pp = prev_point·x⁸` (`10`), `pt = point·x⁸` (`14`), the record read. -/
def pk8Head : List Stmt :=
  [.atom (.mul (.n 6) (.n 2) (.n 0)), .atom (.mul (.n 7) (.n 0) (.n 0)),
    .atom (.mul (.n 8) (.n 7) (.n 7)), .atom (.mul (.n 9) (.n 8) (.n 8)),
    .atom (.mul (.n 10) (.n 3) (.n 9)), .atom (.mul (.n 11) (.n 0) (.n 0)),
    .atom (.mul (.n 12) (.n 11) (.n 11)), .atom (.mul (.n 13) (.n 12) (.n 12)),
    .atom (.mul (.n 14) (.n 4) (.n 13)),
    .atom (.load (.n 15) (.n 6) 0), .atom (.load (.n 16) (.n 6) 11), .atom (.load (.n 17) (.n 6) 22)]

/-- The eight rounds. -/
def pk8Rounds : List Stmt := ((List.range 8).map pkRound).flatten

/-- The next record written, the counter's step. -/
def pk8Tail : List Stmt :=
  [.atom (.load (.n 149) (.n 6) 1), .atom (.const (.n 157) (word 65536 0)),
    .atom (.mul (.n 158) (.n 16) (.n 157)), .atom (.load (.n 158) (.n 6) 12),
    .atom (.load (.n 156) (.n 6) 23),
    .atom (.const (.n 159) (word 2 0)), .atom (.mul (.n 160) (.n 0) (.n 159)),
    .atom (.add (.n 161) (.n 160) (.n 1)), .atom (.const (.n 162) (word 2 0)),
    .atom (.mul (.n 163) (.n 0) (.n 162))]

/-- The loop body's atoms. -/
def pack8Pre : List Stmt := pk8Head ⧺ pk8Rounds ⧺ pk8Tail

theorem pack8Pre_atoms : pack8Pre.all isAtom = true := by decide +kernel

/-- The loop body, the self-call named `name`. -/
def pack8T (name : FnId) : List Stmt :=
  pack8Pre ⧺ [.callIf (.n 161) name [.n 163, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []]

/-- The remainder loop's atoms (parameters `[x1, rem_g, rem_rounds, rem_prev, tabs,
rem_point]`): one round on the record `rounds·x` (`6`), its coordinate at `rem_prev·x`. -/
def packRemPre : List Stmt :=
  [.atom (.mul (.n 6) (.n 2) (.n 0)), .atom (.mul (.n 7) (.n 3) (.n 0)),
    .atom (.load (.n 8) (.n 7) 0), .atom (.load (.n 9) (.n 6) 0), .atom (.load (.n 10) (.n 6) 11)] ⧺
    fsNextT (.n 10) 0 11 ⧺ fsNextT (.n 10) 1 14 ⧺ padRunT 17 ⧺
    [permA (permIns 2 [.n 12, .n 13, .n 15, .n 16] 18) (.n 9) [.n 20, .n 21, .n 22],
      .atom (.mul (.n 23) (.n 5) (.n 0)), .atom (.load (.n 20) (.n 23) 0),
      .atom (.add (.n 24) (.n 8) (.n 20)), .atom (.load (.n 22) (.n 6) 1),
      .atom (.const (.n 25) (word 4 0)), .atom (.mul (.n 26) (.n 10) (.n 25)),
      .atom (.load (.n 26) (.n 6) 12), .atom (.load (.n 27) (.n 6) 22),
      .atom (.mul (.n 28) (.n 24) (.n 11)), .atom (.add (.n 29) (.n 27) (.n 28)),
      .atom (.mul (.n 30) (.n 20) (.n 20)), .atom (.add (.n 31) (.n 8) (.n 30)),
      .atom (.mul (.n 32) (.n 31) (.n 14)), .atom (.add (.n 33) (.n 29) (.n 32)),
      .atom (.load (.n 33) (.n 6) 23),
      .atom (.const (.n 34) (word 2 0)), .atom (.mul (.n 35) (.n 0) (.n 34)),
      .atom (.add (.n 36) (.n 35) (.n 1)), .atom (.const (.n 37) (word 2 0)),
      .atom (.mul (.n 38) (.n 0) (.n 37))]

theorem packRemPre_atoms : packRemPre.all isAtom = true := by decide +kernel

/-- The remainder loop's body, the self-call named `name`. -/
def packRemT (name : FnId) : List Stmt :=
  packRemPre ⧺ [.callIf (.n 36) name [.n 38, .n 1, .n 2, .n 3, .n 4, .n 5], .ret []]

/-- The two helpers' names, by `keccak_layer` specialization: the eight-round loop. -/
def packLoopName : ℕ → FnId
  | 1 => fn_idx% «keccak_layer__L1_loop0»
  | _ => fn_idx% «keccak_layer__L0_loop0»

/-- The remainder loop. -/
def remLoopName : ℕ → FnId
  | 1 => fn_idx% «keccak_layer__L1_loop1»
  | _ => fn_idx% «keccak_layer__L0_loop1»

open LeanVM.Guest.KernelLit in
kernel_rfl pack8_body456 : (fn% «keccak_layer__L1_loop0»).body = pack8T fn_idx% «keccak_layer__L1_loop0»
open LeanVM.Guest.KernelLit in
kernel_rfl pack8_body458 : (fn% «keccak_layer__L0_loop0»).body = pack8T fn_idx% «keccak_layer__L0_loop0»
open LeanVM.Guest.KernelLit in
kernel_rfl packRem_body457 : (fn% «keccak_layer__L1_loop1»).body = packRemT
    fn_idx% «keccak_layer__L1_loop1»
open LeanVM.Guest.KernelLit in
kernel_rfl packRem_body459 : (fn% «keccak_layer__L0_loop1»).body = packRemT
    fn_idx% «keccak_layer__L0_loop1»

theorem find_pack8_456 : coreProgram.find? fn_idx% «keccak_layer__L1_loop0» = some
    fn% «keccak_layer__L1_loop0» :=
  coreProgram_find?_at (j := idx% «keccak_layer__L1_loop0») rfl
theorem find_packRem_457 : coreProgram.find? fn_idx% «keccak_layer__L1_loop1» = some
    fn% «keccak_layer__L1_loop1» :=
  coreProgram_find?_at (j := idx% «keccak_layer__L1_loop1») rfl
theorem find_pack8_458 : coreProgram.find? fn_idx% «keccak_layer__L0_loop0» = some
    fn% «keccak_layer__L0_loop0» :=
  coreProgram_find?_at (j := idx% «keccak_layer__L0_loop0») rfl
theorem find_packRem_459 : coreProgram.find? fn_idx% «keccak_layer__L0_loop1» = some
    fn% «keccak_layer__L0_loop1» :=
  coreProgram_find?_at (j := idx% «keccak_layer__L0_loop1») rfl

/-- The loops' parameters: `[x, bound, rounds, prev_point, point, tabs]` for the eight-round
loop, `[x, bound, rounds, prev_point, tabs, point]` for the remainder loop. -/
def loopParams : List V := [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5]

theorem find_pack8 {first : ℕ} (hf : first < 2) :
    ∃ fn, coreProgram.find? (packLoopName first) = some fn ∧ fn.body = pack8T (packLoopName first) ∧
      fn.params = loopParams := by
  interval_cases first
  · exact ⟨_, find_pack8_458, pack8_body458, rfl⟩
  · exact ⟨_, find_pack8_456, pack8_body456, rfl⟩

theorem find_packRem {first : ℕ} (hf : first < 2) :
    ∃ fn, coreProgram.find? (remLoopName first) = some fn ∧ fn.body = packRemT (remLoopName first) ∧
      fn.params = loopParams := by
  interval_cases first
  · exact ⟨_, find_packRem_459, packRem_body459, rfl⟩
  · exact ⟨_, find_packRem_457, packRem_body457, rfl⟩

/-! ## The steps -/

/-- An iteration of the eight-round loop at `x`: the record `rounds·x` holds a token, cursor and
normalized claim. The eight coordinates and sixteen message words run eight rounds, storing their
challenges and the next record. -/
def Pack8Step (rd : Reader) (rec pp pt x : E) : Prop :=
  ∃ (t cur claim : E) (rs : List E) (ms : List (E × E)) (chs : List E) (claim' t' : E),
    RoundRec rd (rec * x) 0 t cur claim ∧ rs.length = 8 ∧ ReadsAt rd (pp * x ^ 8) rs ∧
      ReadsAt rd cur (ms.flatMap fun m ↦ [m.1, m.2]) ∧
      EqChainR rd rs ms claim t chs claim' t' ∧ ReadsAt rd (pt * x ^ 8) chs ∧
      RoundRec rd (rec * x) 1 t' (cur * gen ^ 16) claim'

/-- An iteration of the remainder loop at `x`: one round, on the coordinate at `prev_point·x`,
its challenge at `point·x`. -/
def PackRemStep (rd : Reader) (rec pp pt x : E) : Prop :=
  ∃ (t cur claim r g1 g2 ch d t' : E),
    RoundRec rd (rec * x) 0 t cur claim ∧ LoadHolds rd (pp * x) 0 r ∧ ReadsAt rd cur [g1, g2] ∧
      PermR rd t (obsMsgs [g1, g2] dsObserve) ch d t' ∧ LoadHolds rd (pt * x) 0 ch ∧
      RoundRec rd (rec * x) 1 t' (cur * gen ^ 2) (claim + (r + ch) * g1 + (r + ch * ch) * g2)

theorem word_16 : word 16 0 = gen ^ 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl]; exact word_two_pow (by decide)

/-! ## Chains over a range -/

/-- **A chain over a range of rounds**: rounds `k .. k + n`, each a permutation continuing the
last's token. -/
theorem eqChainR_range (R G1 G2 CH CL T D : ℕ → E) :
    ∀ n k, (∀ q < n, PermR rd (T (k + q)) (obsMsgs [G1 (k + q), G2 (k + q)] dsObserve) (CH (k + q))
      (D (k + q)) (T (k + q + 1)) ∧ CL (k + q + 1) = CL (k + q) + (R (k + q) + CH (k + q)) *
        G1 (k + q) + (R (k + q) + CH (k + q) * CH (k + q)) * G2 (k + q)) →
    EqChainR rd ((List.range' k n).map R) ((List.range' k n).map fun q ↦ (G1 q, G2 q)) (CL k)
      (T k) ((List.range' k n).map CH) (CL (k + n)) (T (k + n))
  | 0, k, _ => by simp [EqChainR]
  | n + 1, k, h => by
    simp only [List.range'_succ, List.map_cons]
    obtain ⟨hp, hc⟩ := h 0 (by omega)
    simp only [Nat.add_zero] at hp hc
    refine ⟨CH k, D k, T (k + 1), _, hp, rfl, ?_⟩
    rw [← hc]
    have := eqChainR_range R G1 G2 CH CL T D n (k + 1) fun q hq ↦ by
      have := h (q + 1) (by omega)
      rwa [show k + (q + 1) = k + 1 + q by omega] at this
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- Pairs read in order from `p`. -/
theorem readsAt_pairs {p : E} : ∀ (ms : List (E × E)) (o : ℕ),
    (∀ q < ms.length, LoadHolds rd p (o + 2 * q) (ms.getD q (0, 0)).1 ∧
      LoadHolds rd p (o + 2 * q + 1) (ms.getD q (0, 0)).2) →
    ReadsAt rd (p * gen ^ o) (ms.flatMap fun m ↦ [m.1, m.2])
  | [], _, _ => readsAt_nil _ _
  | (g1, g2) :: ms, o, h => by
    have ih := readsAt_pairs ms (o + 2) fun q hq ↦ by
      have := h (q + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      rw [show o + 2 + 2 * q = o + 2 * (q + 1) by ring]
      exact this
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    rw [List.flatMap_cons, show [(g1, g2).1, (g1, g2).2] = [g1, g2] from rfl, List.cons_append,
      List.cons_append, List.nil_append]
    intro k hk
    rcases k with _ | _ | k
    · simpa [loadHolds_mul_gen_pow] using h0.1
    · simpa [loadHolds_mul_gen_pow] using h0.2
    · have := ih k (by simpa using hk)
      rw [loadHolds_mul_gen_pow] at this ⊢
      simpa [show o + 2 + k = o + (k + 2) by ring] using this

theorem gen_pow_eight_of (x a b c : E) (ha : a = x * x) (hb : b = a * a) (hc : c = b * b) :
    c = x ^ 8 := by
  subst ha hb hc; ring

/-! ## The eight-round step -/

theorem pk8_mem_round {q : ℕ} (hq : q < 8) {a : Atom} (ha : Stmt.atom a ∈ pkRound q) :
    Stmt.atom a ∈ pack8Pre :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.2 ⟨pkRound q, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ha⟩))

/-- **The eight-round loop's step**: at depth `d + 1` and `x`, an iteration's meaning, and the
call at `x·g` one level shallower unless `x·g = step_g`. -/
theorem pack8_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = pack8T name) (hp : fn.params = loopParams) (d : ℕ)
    (x hg rec pp pt tb : E) (h : coreProgram.relN rd (d + 1) name [x, hg, rec, pp, pt, tb] []) :
    Pack8Step rd rec pp pt x ∧
      (x * gen + hg ≠ 0 → coreProgram.relN rd d name [x * gen, hg, rec, pp, pt, tb] []) := by
  obtain ⟨fn', hf', σ, hpar, hbody⟩ := h
  rw [hf] at hf'
  cases hf'
  rw [hp] at hpar
  simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpar
  rw [hb, pack8T, holdsList_append] at hbody
  obtain ⟨H, hc⟩ := (holdsList_atoms (allAtoms_of_all pack8Pre_atoms) _ _).1 hbody
  simp only [Stmt.HoldsList, Stmt.Holds] at hc
  obtain ⟨-, hcall, -⟩ := hc
  have HH : ∀ a, Stmt.atom a ∈ pk8Head → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_left _ (List.mem_append_left _ ha))
  have HT : ∀ a, Stmt.atom a ∈ pk8Tail → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_right _ ha)
  have HR : ∀ q < 8, ∀ a, Stmt.atom a ∈ pkRound q → a.Holds rd σ := fun q hq a ha ↦
    H a (pk8_mem_round hq ha)
  simp only [pk8Head, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds,
    Stmt.atom.injEq, forall_eq] at HH
  have ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, L15, L16, L17⟩ := HH
  simp only [pk8Tail, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds,
    Stmt.atom.injEq, forall_eq] at HT
  have ⟨S149, e157, e158, S158, S156, e159, e160, e161, e162, e163⟩ := HT
  have hz : ∀ v ∈ [26, 27], σ (.n v) = 0 := by
    intro v hv
    have := HR 0 (by omega) (.const (.n v) (word 0 0)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [pkRound, packRoundT, pkPre, padRunT])
    simpa [Atom.Holds, word_zero] using this
  have F := fun q (hq : q < 8) ↦ packRound_facts (HR q hq) (hz 26 (by simp)) (hz 27 (by simp))
  have hx8 : σ (.n 9) = σ (.n 0) ^ 8 := gen_pow_eight_of _ _ _ _ e7 e8 e9
  have hx12 : σ (.n 13) = σ (.n 0) ^ 8 := gen_pow_eight_of _ _ _ _ e11 e12 e13
  let R : ℕ → E := fun q ↦ σ (.n (pkB q))
  let G1 : ℕ → E := fun q ↦ σ (.n (pkB q + 1))
  let G2 : ℕ → E := fun q ↦ σ (.n (pkB q + 4))
  let CH : ℕ → E := fun q ↦ σ (.n (pkC q))
  let CL : ℕ → E := fun q ↦ σ (.n (pkCl q))
  let T : ℕ → E := fun q ↦ σ (.n (pkTok q))
  let D : ℕ → E := fun q ↦ σ (.n (pkC q + 1))
  have hch := eqChainR_range (rd := rd) R G1 G2 CH CL T D 8 0 fun q hq ↦ by
    obtain ⟨-, -, -, -, hp, hv⟩ := F q hq
    simp only [Nat.zero_add]
    refine ⟨?_, ?_⟩
    · simpa [T, D, CH, G1, G2, pkTok] using hp
    · simpa [CL, R, CH, G1, G2, pkCl] using hv
  refine ⟨⟨T 0, σ (.n 16), CL 0, (List.range' 0 8).map R,
    (List.range' 0 8).map fun q ↦ (G1 q, G2 q), (List.range' 0 8).map CH, CL 8, T 8,
    ?_, by simp, ?_, ?_, hch, ?_, ?_⟩, ?_⟩
  · rw [← e6]
    exact ⟨L15, L16, L17⟩
  · intro k hk
    simp only [List.length_map, List.length_range'] at hk
    have := (F k hk).1
    rw [e10, hx8] at this
    simpa [R] using this
  · have := readsAt_pairs (rd := rd) (p := σ (.n 16)) ((List.range' 0 8).map fun q ↦ (G1 q, G2 q)) 0
      fun q hq ↦ by
        simp only [List.length_map, List.length_range'] at hq
        have h1 := (F q hq).2.1
        have h2 := (F q hq).2.2.1
        simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range' hq, Option.map_some, Option.getD_some, G1, G2]
        exact ⟨by simpa using h1, by simpa using h2⟩
    simpa using this
  · intro k hk
    simp only [List.length_map, List.length_range'] at hk
    have := (F k hk).2.2.2.1
    rw [e14, hx12] at this
    simpa [CH] using this
  · rw [← e6]
    refine ⟨by simpa [T, pkTok, pkC] using S149, ?_, by simpa [CL, pkCl, pkC, krCap] using S156⟩
    rw [e158, e157, show (65536 : ℕ) = 2 ^ 16 from rfl, word_two_pow (by decide)] at S158
    exact S158
  · intro hne
    have e : σ (.n 161) = σ (.n 0) * gen + σ (.n 1) := by rw [e161, e160, e159, word_gen]
    have e' : σ (.n 163) = σ (.n 0) * gen := by rw [e163, e162, word_gen]
    have := hcall (by rw [e]; exact hne)
    simpa [e'] using this

/-- **The remainder loop's step**: at depth `d + 1` and `x`, an iteration's meaning, and the call
at `x·g` one level shallower unless `x·g = rem_g`. -/
theorem packRem_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = packRemT name) (hp : fn.params = loopParams) (d : ℕ)
    (x hg rec pp tb pt : E) (h : coreProgram.relN rd (d + 1) name [x, hg, rec, pp, tb, pt] []) :
    PackRemStep rd rec pp pt x ∧
      (x * gen + hg ≠ 0 → coreProgram.relN rd d name [x * gen, hg, rec, pp, tb, pt] []) := by
  obtain ⟨fn', hf', σ, hpar, hbody⟩ := h
  rw [hf] at hf'
  cases hf'
  rw [hp] at hpar
  simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hpar
  rw [hb, packRemT, holdsList_append] at hbody
  obtain ⟨H, hc⟩ := (holdsList_atoms (allAtoms_of_all packRemPre_atoms) _ _).1 hbody
  simp only [Stmt.HoldsList, Stmt.Holds] at hc
  obtain ⟨-, hcall, -⟩ := hc
  simp only [packRemPre, fsNextT, fsPackT, padRunT, permA, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds, Stmt.atom.injEq,
    forall_eq] at H
  have ⟨e6, e7, L8, L9, L10, L11, e12, e13, L14, e15, e16, e17, e18, e19, hk, e23, L20, e24,
    L22, e25, e26, L26, L27, e28, e29, e30, e31, e32, e33, L33, e34, e35, e36, e37, e38⟩ := H
  have hm : (permIns 2 [.n 12, .n 13, .n 15, .n 16] 18).map σ =
      obsMsgs [σ (.n 11), σ (.n 14)] dsObserve := by
    simp only [permIns, List.take, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [e12, e13, e15, e16, e18, e19, word_zero]
    rfl
  have hk' : PermR rd (σ (.n 9)) (obsMsgs [σ (.n 11), σ (.n 14)] dsObserve) (σ (.n 20))
      (σ (.n 21)) (σ (.n 22)) := by
    rw [← hm]
    exact hk.2.2
  refine ⟨⟨σ (.n 9), σ (.n 10), σ (.n 27), σ (.n 8), σ (.n 11), σ (.n 14), σ (.n 20), σ (.n 21),
    σ (.n 22), ?_, ?_, ?_, hk', ?_, ?_⟩, ?_⟩
  · rw [← e6]
    exact ⟨L9, L10, L27⟩
  · rw [← e7]; exact L8
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · exact L11
    · exact L14
  · rw [← e23]; exact L20
  · rw [← e6]
    refine ⟨L22, ?_, ?_⟩
    · rw [e26, e25, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)] at L26
      exact L26
    · rw [e33, e32, e31, e30, e29, e28, e24] at L33
      exact L33
  · intro hne
    have e : σ (.n 36) = σ (.n 0) * gen + σ (.n 1) := by rw [e36, e35, e34, word_gen]
    have e' : σ (.n 38) = σ (.n 0) * gen := by rw [e38, e37, word_gen]
    have := hcall (by rw [e]; exact hne)
    simpa [e'] using this

end
end LeanVM.Guest.B1.VerifySub

/-
  LeanVM.Guest.B1.Whir.OsSites

  `open_stacked`'s permutations: their cells and the Spec's sponges they permute.
-/

module

public import LeanVM.Guest.B1.Whir.Template
public import LeanVM.Guest.B1.Whir.RoundComplete
public import LeanVM.Guest.B1.Whir.CRounds
public import LeanVM.Guest.B1.Fs.Templates

/-!
# `open_stacked`'s permutations

* `OsSite`: a permutation of the template, its message cells, token, output values and the Spec's sponge it
  permutes. `osSites c A0 D`: the template's, in order, along `osLevels`: from the state `A0` the parameter token
  names, a level's rounds chained by `rdS1`, `rdS3` and `roundState`, the commitment's nonce permutation continuing
  the state `(D l).P` (after the OOD squeezes) over the OOD value and the nonce, `λ` the squeeze of `(D l).Q` (after
  the positions' squeezes), its permutation the next level's start.
* `PermD σ x`: the site's words are its sponge's.

The definitions read the template and the sponge alone, not the guest's core IR, so that the blocks'
completeness modules (`Whir/CRoundsA`, `CLvCommit`, `CLvLam`, `CLevel`) state their permutations' words.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The permutations -/

/-- **A permutation of the template**: its message cells, its token, its first output value (the challenge cell,
then the second cell and the token it writes), the Spec's sponge it permutes, and whether its token comes from
outside the chain of the body's permutations (a parameter or a callee's return). -/
structure OsSite where
  ins : List ℕ
  tok : ℕ
  out : ℕ
  s : Fs
  ext : Bool

/-- The site's statement. -/
def OsSite.stmt (x : OsSite) : Stmt := osKeccak x.ins x.tok x.out

/-- **The site's words are its sponge's**: its message cells the waiting scalars' (`permMsgs`), its challenge cell
and second cell the permutation's. -/
def PermD (σ : Val) (x : OsSite) : Prop :=
  (x.ins.map fun j ↦ σ (.n j)) = permMsgs x.s.pend ∧ σ (.n x.out) = challengeOf x.s.perm ∧
    σ (.n (x.out + 1)) = powCell x.s.perm

/-- **A level's Spec data the permutations read**: the rounds' words, five a round; the state the commitment's
nonce permutation continues (after the OOD point's squeezes), the OOD value and the query nonce it absorbs; the
state `λ`'s squeeze permutes (after the positions' squeezes). -/
structure OsLvSp where
  rw : List E
  P : KeccakState
  y0 : E
  nq : E
  Q : KeccakState

instance : Inhabited OsLvSp := ⟨⟨[], default, 0, 0, default⟩⟩

/-- A round's three permutations from the value `b`, the token `tok`, the state `A` and its words `xs`. -/
def osRoundSites (c : OsCfg) (b tok : ℕ) (ext : Bool) (A : KeccakState) (xs : List E) : List OsSite :=
  [⟨osMsg [b + 1, b + 2, b + 4, b + 5, b + 7, b + 8, b + 10, b + 11] (osZ c), tok, b + 12,
      ⟨A, [(xs.getD 0 0, dsObserve), (xs.getD 1 0, dsObserve), (xs.getD 2 0, dsObserve),
        (xs.getD 3 0, dsObserve)]⟩, ext⟩,
    ⟨osMsg [b + 16, b + 17] (osZ c), b + 14, b + 18, ⟨rdS1 A xs, [(xs.getD 4 0, dsPowNonce)]⟩, false⟩,
    ⟨osMsg [] (osZ c), b + 20, osRoundC b, ⟨rdS3 A xs, []⟩, false⟩]

/-- The rounds `i .. i + n - 1`'s permutations, from the state `A` and their words `xs`. -/
def osRoundsSites (c : OsCfg) : ℕ → ℕ → OsSt → Bool → KeccakState → List E → List OsSite
  | _, 0, _, _, _, _ => []
  | i, n + 1, s, ext, A, xs =>
    osRoundSites c s.k s.tok ext A (xs.take 5) ++
      osRoundsSites c (i + 1) n (osRound c i s).2 false (roundState A (xs.take 5)) (xs.drop 5)

/-- The state after `n` rounds from `A` over the words `xs`. -/
def osRoundsA : ℕ → KeccakState → List E → KeccakState
  | 0, A, _ => A
  | n + 1, A, xs => osRoundsA n (roundState A (xs.take 5)) (xs.drop 5)

/-- `squeeze_point_from`'s returned token in a non-final level's message (`osCommit`'s `q`). -/
def osCommitQ (c : OsCfg) (lvl : ℕ) (s : OsSt) : ℕ :=
  let cu := osCurS { s with k := s.k + 2 }
  let r := cu.2.2.k
  let g := r + 4 + gcLen levelOodGrind - 2
  (osMatS c.plan (osOodz c) ((lvl + 1) * ligColsCap) { cu.2.2 with k := g + 2 }).2.2.k

/-- A non-final level's next commitment's permutation: the OOD value and the query nonce on `P`. -/
def osCommitSite (c : OsCfg) (lvl : ℕ) (s : OsSt) (d : OsLvSp) : OsSite :=
  let q := osCommitQ c lvl s
  ⟨osMsg [q + 1 + 1, q + 1 + 2, q + 1 + 4, q + 1 + 5] (osZ c), q, q + 1 + 6,
    ⟨d.P, [(d.y0, dsObserve), (d.nq, dsPowNonce)]⟩, true⟩

/-- A non-final level's `λ`: the squeeze of `Q`, from `level_positions`' returned token. -/
def osLamSite (c : OsCfg) (s : OsSt) (d : OsLvSp) : OsSite := ⟨osMsg [] (osZ c), s.tok, s.k, ⟨d.Q, []⟩, true⟩

/-- The state entering a level's `λ`: after its message, the query grind and the positions. -/
def osLamSt (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : OsSt :=
  (osPositions c lvl (osQGrind (osCommit c lvl lv (osRounds c lv.foldsOff lv.folds (osRates c lvl s).2).2).2).2).2

/-- **A level's permutations**: its rounds', then, at a non-final level, its commitment's and `λ`'s. -/
def osLevelSites (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) (ext : Bool) (A : KeccakState) (d : OsLvSp) :
    List OsSite :=
  osRoundsSites c lv.foldsOff lv.folds (osRates c lvl s).2 ext A d.rw ++
    if lvl = c.yrLevel then []
    else [osCommitSite c lvl (osRounds c lv.foldsOff lv.folds (osRates c lvl s).2).2 d,
      osLamSite c (osLamSt c lvl lv s) d]

/-- The levels `lvl ..`'s permutations, from the state `A`; the next level starts at `λ`'s permutation. -/
def osLevelsSites (c : OsCfg) (D : ℕ → OsLvSp) : ℕ → List OsLv → OsSt → Bool → KeccakState → List OsSite
  | _, [], _, _, _ => []
  | lvl, lv :: rest, s, ext, A =>
    osLevelSites c lvl lv s ext A (D lvl) ++
      osLevelsSites c D (lvl + 1) rest (osLevel c lvl lv s).2 (decide (lvl = c.yrLevel)) (⟨(D lvl).Q, []⟩ : Fs).perm

/-- **The template's permutations**, from the state `A0` the parameter token names, the levels' data `D`. -/
def osSites (c : OsCfg) (A0 : KeccakState) (D : ℕ → OsLvSp) : List OsSite :=
  osLevelsSites c D 0 c.levels (osHead c).2 true A0

end
end LeanVM.Guest.B1.Whir

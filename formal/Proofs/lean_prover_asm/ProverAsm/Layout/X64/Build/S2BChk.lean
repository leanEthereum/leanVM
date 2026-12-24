module

public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# `split_stack` (S2), its placements: the leaves' ghosts and conditions

A step of the placements needs more of a leaf than that it is an edge (`leafOkB`): which way the scan's tests went
(placement `k` `None` or `Some`, the pairs' `Vec` full or not, fewer than two pairs or not), the ghosts the edge
gives (placement `k`'s two words, the pairs' new capacity, pointer and length), a call's arguments, and the pair a
push writes. A family's check `f` says these of every leaf; `walkOkBG` checks `leafOkBF` and `f` on each leaf of one
walk, so each walk runs once, and `walkOkBG_leaves` gives both back.

- `fA k`, `fM1 k`, `fM1b k`, `fB k`, `fRv k`, `fP k`: the scan's families at placement `k`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The combined check -/

/-- Every leaf of the walk from `A` passes `f`. -/
def walkB (A : Cut2) (f : Leaf → Bool) : Bool :=
  match run code jt cutsB A.i A.S with
  | some lv => lv.all f
  | none => false

/-- **The walk from `A` ends, every leaf `leafOkBF`'s and `f`'s**: one run for both checks. -/
def walkOkBG (A : Cut2) (tgt : Nat → Option EdgeB) (f : Leaf → Bool) : Bool :=
  match run code jt cutsB A.i A.S with
  | some lv => lv.all fun lf => leafOkBF A tgt (limS2 A) lf && f lf
  | none => false

/-- **`walkOkBG` gives each leaf's checks**: `leafOkB` and `f`. -/
theorem walkOkBG_leaves {A : Cut2} {tgt : Nat → Option EdgeB} {f : Leaf → Bool} (h : walkOkBG A tgt f = true) :
    (match run code jt cutsB A.i A.S with
      | some lv => lv.all fun lf => leafOkB A tgt (limS2 A) lf && f lf
      | none => false) = true := by
  unfold walkOkBG at h
  split at h
  · rename_i lv hlv
    simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
    exact fun lf hl => ⟨leafOkB_of_F (h lf hl).1, (h lf hl).2⟩
  · cases h

/-- `walkOkBG` gives `walkOkB`. -/
theorem walkOkB_of_G {A : Cut2} {tgt : Nat → Option EdgeB} {f : Leaf → Bool} (h : walkOkBG A tgt f = true) :
    walkOkB A tgt = true := by
  have := walkOkBG_leaves h
  unfold walkOkB
  split at this
  · rename_i lv hlv
    rw [hlv]
    simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢
    exact fun lf hl => (this lf hl).1
  · cases this

/-! ## A leaf's parts -/

/-- The ghosts the edge at a leaf gives (`σB` of `tgt`'s edge at its directive or its call's return). -/
def σAt (tgt : Nat → Option EdgeB) (lf : Leaf) : List (Nat × Sym) :=
  match lf.stop with
  | .at i => ((tgt i).map (σB · lf.S)).getD []
  | .call _ r => ((tgt r).map (σB · lf.S)).getD []
  | .callAt _ r => ((tgt r).map (σB · lf.S)).getD []
  | _ => []

/-- The regions the edge at a leaf inherits (`pB`). -/
def pAt (A : Cut2) (tgt : Nat → Option EdgeB) (lf : Leaf) : Nat :=
  match lf.stop with
  | .at i => ((tgt i).map fun e => pB (σB e lf.S) [] A e.B).getD 0
  | .call _ r => ((tgt r).map fun e => pB (σB e lf.S) (exOf e.res e.resM) A e.B).getD 0
  | .callAt _ r => ((tgt r).map fun e => pB (σB e lf.S) (exOf e.res e.resM) A e.B).getD 0
  | _ => 0

/-- The ghosts `l` each `σ`'s entry, and every other entry of `σ` the ghost itself. -/
def σIs (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool :=
  l.all (fun q => σ.lookup q.1 == some q.2) && σ.all fun q => l.any (·.1 == q.1) || q.2 == .var q.1

/-- The conditions `l` among `cs`. -/
def hasC (cs : List (SBool × Bool)) (l : List (SBool × Bool)) : Bool := l.all cs.contains

/-- A stop call's leaf. -/
def stopLf (lf : Leaf) : Bool := match lf.stop with | .at i => stopSites.contains i | _ => false

/-- The leaf is at directive `i`. -/
def atI (lf : Leaf) (i : Nat) : Bool := lf.stop == .at i

/-- The leaf calls `l`, returning at `r`, RSP the callees' return slot. -/
def callI (lf : Leaf) (l : Label) (r : Nat) : Bool := lf.stop == .call l r && lf.S.reg .rsp == some (.ptr 0 0)

/-- The register `r` of the leaf holds `v`. -/
def regIs (lf : Leaf) (r : Reg64) (v : Sym) : Bool := lf.S.reg r == some v

/-- The leaf `S` holds the word `v` at `off` of region `r`, its `8` bytes each. -/
def wordsIn (S : SState) (r off : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun i => findWrite r (off + i) (S.mem ++ S.known) == some (v, i)

/-! ## The scan's conditions -/

/-- Ghost `j` is `0` (a null pointer test). -/
def zeroC (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

/-- Placement `k`'s tag word is not `1` (`None`). -/
def tagC (k : Nat) : SBool := .not (.cmp .eq .W64 (.load (rD + 2) (24 * k) 8) (.lit 1))

/-- The pairs' length is not their capacity. -/
def lenC : SBool := .not (.cmp .eq .W64 (.var 168) (.var 167))

/-- At least two pairs. -/
def twoC : SBool := .not (.cmp .ult .W64 (.var 168) (.lit 2))

/-- Placement `k`'s two words, ghosts 169 and 170. -/
def plW (k : Nat) : List (Nat × Sym) := [(169, .load (rD + 2) (24 * k + 8) 8), (170, .load (rD + 2) (24 * k + 16) 8)]

/-- The pair `(i, 169, 170)` written at `off` of region `r`. -/
def pairIn (S : SState) (r off i : Nat) : Bool :=
  wordsIn S r off (.lit i) && wordsIn S r (off + 8) (.var 169) && wordsIn S r (off + 16) (.var 170)

/-! ## The scan's families -/

/-- The leaf is the edge to `tgt`'s cut at `i` from `A`, its ghosts `l` (`σIs`), the first `n` regions inherited. -/
def edgeTo (A : Cut2) (tgt : Nat → Option EdgeB) (lf : Leaf) (i : Nat) (l : List (Nat × Sym)) (n : Nat) : Bool :=
  atI lf i && σIs (σAt tgt lf) l && pAt A tgt lf == n

/-- The leaf calls `c` returning at `r` to `tgt`'s cut from `A`, its ghosts `l`, the first `n` regions inherited. -/
def callTo (A : Cut2) (tgt : Nat → Option EdgeB) (lf : Leaf) (c : Label) (r : Nat) (l : List (Nat × Sym))
    (n : Nat) : Bool :=
  callI lf c r && σIs (σAt tgt lf) l && pAt A tgt lf == n

/-- `c829P`: to `cA 0`, the placements' base (ghost 171) `R15 - 5040`, the start's ghost 40. -/
def f829 (lf : Leaf) : Bool :=
  stopLf lf ||
    edgeTo c829P tgt829 lf 839 [(171, .bin .sub .W64 (.bin .add .W64 (.var 40) (.lit 5040)) (.lit 5040))] (rD + 2)

/-- `cA k`: placement `k` `None`, on to `cA (k + 1)`; `Some`, `malloc` of `96` bytes, its words 169, 170; past the
last, to the join with no pairs (the dangling `8`, length and capacity `0`). -/
def fA (k : Nat) (lf : Leaf) : Bool :=
  stopLf lf ||
    (decide (k < 210) && edgeTo (cA k) (tgtA k) lf 839 [] (rD + 3) && hasC lf.conds [(tagC k, true)]) ||
    (decide (k < 210) && callTo (cA k) (tgtA k) lf "malloc" 853 (plW k) (rD + 3) &&
      hasC lf.conds [(tagC k, false)] && regIs lf .rdi (.lit 96)) ||
    (k == 210 && edgeTo (cA k) (tgtA k) lf 907
      [(165, .label ".LCPI325_1"), (166, .lit 8), (167, .lit 0), (168, .lit 0)] (rD + 2))

/-- `cM1 k`: the block not null, on to `cM1b k`. -/
def fM1 (k : Nat) (lf : Leaf) : Bool :=
  stopLf lf || (edgeTo (cM1 k) (tgtM1 k) lf 855 [] (rD + 3) && hasC lf.conds [(zeroC 166, false)])

/-- `cM1b k`: the first pair `(k, 169, 170)` written, capacity `4`, length `1`, on to `cB (k + 1)`. -/
def fM1b (k : Nat) (lf : Leaf) : Bool :=
  stopLf lf ||
    (edgeTo (cM1b k) (tgtM1b k) lf 865 [(167, .lit 4), (166, .ptr (rD + 3) 0), (168, .lit 1)] (rD + 3) &&
      pairIn lf.S (rD + 3) 0 k)

/-- `cB k`: placement `k` `None`, on to `cB (k + 1)`; `Some` with room, to the push `cP (k + 1)`; `Some` and full,
`do_reserve_and_handle` of the pairs' `Vec` (RDI) by one (RSI the length, RDX `1`, RCX `8`, R8 `24`); past the
last, to the sort (two pairs or more) or the join. -/
def fB (k : Nat) (lf : Leaf) : Bool :=
  stopLf lf ||
    (decide (k < 210) && edgeTo (cB k) (tgtB k) lf 865 [] (rD + 3) && hasC lf.conds [(tagC k, true)]) ||
    (decide (k < 210) && edgeTo (cB k) (tgtB k) lf 885 ((172, slotS) :: plW k) (rD + 3) &&
      hasC lf.conds [(lenC, true), (tagC k, false)]) ||
    (decide (k < 210) &&
      callTo (cB k) (tgtB k) lf ProverAsm.Statement.RawVec.coreReserveSym 883 (plW k) (rD + 3) &&
      hasC lf.conds [(lenC, false), (tagC k, false)] && regIs lf .rdi (.ptr 0 1352) && regIs lf .rsi (.var 168) &&
      regIs lf .rdx (.lit 1) && regIs lf .rcx (.lit 8) && regIs lf .r8 (.lit 24)) ||
    (k == 210 && edgeTo (cB k) (tgtB k) lf 1408 [] (rD + 2) && hasC lf.conds [(twoC, true)]) ||
    (k == 210 && edgeTo (cB k) (tgtB k) lf 907 [(165, .label ".LCPI325_1")] (rD + 2) &&
      hasC lf.conds [(twoC, false)])

/-- `cRv k`: on to the push, its slot. -/
def fRv (k : Nat) (lf : Leaf) : Bool :=
  stopLf lf || edgeTo (cRv k) (tgtRv k) lf 885 [(172, slotS)] (rD + 3)

/-- `cP k`: the pair `(k - 1, 169, 170)` written at the slot, the length one more, on to `cB k`. -/
def fP (k : Nat) (lf : Leaf) : Bool :=
  stopLf lf ||
    (edgeTo (cP k) (tgtP k) lf 865 [(168, .bin .add .W64 (.var 168) (.lit 1))] (rD + 3) &&
      pairIn lf.S (rD + 3) 0 (k - 1))

end

end ProverAsm.Layout.X64.Build

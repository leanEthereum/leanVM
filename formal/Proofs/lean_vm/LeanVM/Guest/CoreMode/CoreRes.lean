/-
  LeanVM.Guest.CoreMode.CoreRes

  The residuals the core route takes, by family: a heap certificate's statements on core names that
  its honest instances make true (`resFam_inst`, in `EndExecCoreRes`).
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.CoreMode.CoreGhost
public import LeanVM.Guest.CoreMode.Fam.SelDefs
public import LeanVM.Guest.CoreMode.Fam.TermDefs
public import LeanVM.Guest.CoreMode.Gen.FnData
public import LeanVM.Guest.CoreMode.Fam.PathDefs
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.CoreMode.HeapCRun

/-!
# Residual families on core names

A heap certificate (`HCert.res`) lists statements on core names (`CRes`) its witnesses use. The core
route takes a function's residuals when each is of a family (`resFam`), a decidable check on the
function's own code whose soundness at its honest instances is proved once, in `EndExecCoreRes`
(`resFam_inst`):

* `rc`: `e(x) < n` (`.lt (.val x) (.num n)`), the value `x` range checked on every returning path
  against a constant `g^(N - 1)`, `N ≤ n` (`Res.rcBound` of the top-level atoms, `Res.topAtoms`), from
  the instance's path;
* `sel`: the same, `x` a top-level selector of `m ≤ n` arms (`Res.topSels`), from its path; and
  `e(x·g^c) < n` (`.lt (.mono ⟨[(x, 1)], c⟩) (.num n)`) for such a selector of `m` arms, `m + c ≤ n`;
* `exp`: the same, `n ≥ 2^28`, `x` a parameter an entry run bounds (so `g^e`, `e < 2^62`, `ExpW`) and
  `q = b·x` with `b` and `q` dereferenced on every returning path: `e` is the difference of two
  addresses, below `2^28` (the emitter's `e(x) < 2^62 - 1` for a run's root, `opening_queries__*`);
* `addr`: the same, `x = g^e` with `e` at most a bound `expM` reads off the top-level atoms: products of
  addresses dereferenced, bits' powers and constant powers of `g`; and `e(Π xᵢ^aᵢ·g^off) < n` from such bounds `Mᵢ`,
  `Σ aᵢ·Mᵢ + off < n` (`topProd`);
* `rcv`: `e(x) < e(p·g)` (`.lt (.val x) (.mono ⟨[(p, 1)], 1⟩)`), the value `x` range checked against the value
  `p` among the top-level atoms;
* `rcn`: `e(x) < e(p)` (`.lt (.val x) (.val p)`), the value `x` range checked against `k = p·w`, `w` the constant
  `g⁻¹`, among the top-level atoms;
* `under g r`: a residual of a family, the branch conditions `g` aside.
* `split` (`splitRes`): a function's `g`-power `n = q^S·r` split from hinted bits (its own family, `Fn/<f>/Fam.lean`),
  from the bits' booleanity on its path (`EndExecCoreSplit`): exponent bounds of `q`, `q^S` and `r` times constants, of
  `q^S·g^c` below `n` under an arm `j > c` of the selector `r`, and the loop's strided runs below `e(q)` inside
  `[0, e(n))`.
* `neg` (`negFam`): under a condition `k ≠ 0`, `e(x·v·g^off) < n`, `v` the constant `g⁻¹` of the arm `k ≠ 0` takes,
  `k = y + g^off`, `y = x·g^off` (so `x ≠ 1`), `x` and `y` range checked, `y` below `g^(n + 1)`; and
  `e(Π xᵢ^aᵢ·g^off) < n` from the arm `k ≠ 0` takes (`nzAtoms`, `armM`): each `xᵢ = g^eᵢ`, `eᵢ ≤ Mᵢ`, `xᵢ` range
  checked there against a constant `g^Mᵢ` (`Res.rcBound`) or `Mᵢ` a bound `expM` reads off that arm's atoms (a `DEREF`
  through `xᵢ`, `assert_gpow`), `Σ aᵢ·Mᵢ + off < n`; and `g^j` below `Π xᵢ^aᵢ·g^off`, `j ≤ off`, `k = x + 1` among the
  atoms the conditions give (`condAtoms`, so `x ≠ 1`), `x` one of the `xᵢ`, the product bounded by `topProd` (`nzLo`).
* `path` (`pathRc`): under branch conditions naming a path down nested branches (`condPath`), `e(x) < e(p)`, `x` range
  checked against `k`, `p = k·g`, among the atoms the path passes (`Res.pathAtoms`, `rcGen`).

These name no ghost value (`CRes.vals`, below `GB`), so they hold at an honest valuation whatever its
ghost words (`CRes.holds_congr`). These name ghosts:
* `ml` (`mlSub`): a ghost family specialization's read in claim `jj`'s slot `[slot]·Π[gap_i]·g^(S jj+d)`,
  `S = slotStride`, lies in its caller's claim table, the run `[ghost₀]·g^(S j+d)`, `j` below the exponent of its
  parameter `limit` (its ghost the caller's cell `2`), its shape and its soundness its function's own
  (`FnReg.mlLoops`, `EndExec.MlLoopOk`);
* `cm` (`cmSub`): the same for a callee whose ghosts are its caller's table and count of slots, the slots it reads named
  by gaps or by offsets (`CmReads`), its shape and its soundness its function's own (`FnReg.cmLoops`,
  `EndExec.CmLoopOk`);
* `st` (`stSub`): a loop's read `[cur]·g^c` past its cursor `cur` lies in its caller's proof stream, the run
  `[ghost₀]·[0, 4096)` (its ghosts the caller's stream and frame)
  (`EndExecCoreSt`);
* `lk` (`lkSub`, `CoreResG.lean`): a function with a passed stream (`lkK`): its residuals over its last ghost, the
  word its callers pass down to it, are its family's (`FnReg.lkFams`), whose soundness is its function's own
  (`EndExec.LkFnOk`).

Each function's own families, read off its own data, are in its own modules (`CoreMode/Fn/<f>/Fam.lean`, registered in
`FnReg.fams`, `FnReg.gwFams`, `CoreMode/FnReg.lean`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **The semantic contracts of the guest's functions**, by index (`FnReg.sems`). -/
def FnReg.semOf (f : FnId) : Option SemC := FnReg.sems.lookup f

/-- The runs function `f`'s semantic obligations take as written at entry (`FnReg.semReqs`), none by default. -/
def FnReg.semReqOf (f : FnId) : List CRun := (FnReg.semReqs.lookup f).getD []

/-- What function `f`'s semantic obligations take as written by a callee, by callee (`FnReg.semPosts`), none by
default: cells and runs it guarantees, then pointer runs it guarantees, each with its offsets. -/
def FnReg.semPostOf (f : FnId) : List (FnId × List CCell × List CRun × List (CRun × List ℕ)) :=
  (FnReg.semPosts.lookup f).getD []

/-- **The body values a function's ghost words are** (`FnReg.vgLoops`), if it is listed: ghost `j` the value `vs[j]`. -/
def vgK (fn : Fn) : Option (List ℕ) := FnReg.vgLoops.lookup fn.id

/-- **`x` the quotient of two addresses**: atoms `q = b·x` (or `x·b`) and `DEREF`s through `b` and
`q` at offset `0`. -/
def expDiff (as : List Atom) (x : V) : Bool :=
  as.any fun
    | .mul q a b => (decide (b = x) && expLd as a && expLd as q) || (decide (a = x) && expLd as b && expLd as q)
    | _ => false
where
  /-- A `DEREF` through `p` at offset `0` among the atoms. -/
  expLd (as : List Atom) (p : V) : Bool := as.any fun
    | .load _ p' 0 => decide (p' = p)
    | _ => false

/-- **A run of constant bounds inside one of the same bases** (`subRC`): `[b]·g^a·g^(S·j)`, `l ≤ j < h`, among
`[b]·g^a'·g^(S·j')`, `l' ≤ j' < h'`: one stride `S > 0`, `a' ≤ a`, `S ∣ a - a'`, the shifted bounds inside. -/
def subRC (q r : CRun) : Bool :=
  match q.lo, q.hi, r.lo, r.hi with
  | .num l, .num h, .num l', .num h' =>
      basesBeq q.base.bases r.base.bases && Nat.beq q.stride r.stride && Nat.blt 0 q.stride &&
        Nat.ble r.base.off q.base.off && Nat.beq ((q.base.off - r.base.off) % q.stride) 0 &&
        Nat.ble l' (l + (q.base.off - r.base.off) / q.stride) &&
        Nat.ble (h + (q.base.off - r.base.off) / q.stride) h' && Nat.blt l capE && Nat.blt h capE &&
        Nat.blt l' capE && Nat.blt h' capE
  | _, _, _, _ => false

/-- **A run of constant bounds inside one of the same bases, its stride a multiple** (`subRCm`): `[b]·g^a·g^(S·j)`,
`l ≤ j < h`, among `[b]·g^a'·g^(S'·j')`, `l' ≤ j' < h'`: `S' > 0`, `S' ∣ S`, `a' ≤ a`, `S' ∣ a - a'`, its cell `j` the
cell `k + (S / S')·j` of the second (`k = (a - a') / S'`), inside its bounds. -/
def subRCm (q r : CRun) : Bool :=
  match q.lo, q.hi, r.lo, r.hi with
  | .num l, .num h, .num l', .num h' =>
      basesBeq q.base.bases r.base.bases && Nat.blt 0 r.stride && Nat.beq (q.stride % r.stride) 0 &&
        Nat.ble r.base.off q.base.off && Nat.beq ((q.base.off - r.base.off) % r.stride) 0 &&
        Nat.ble l' ((q.base.off - r.base.off) / r.stride + q.stride / r.stride * l) &&
        Nat.blt ((q.base.off - r.base.off) / r.stride + q.stride / r.stride * (h - 1)) h' && Nat.blt l capE &&
        Nat.blt h capE && Nat.blt l' capE && Nat.blt h' capE
  | _, _, _, _ => false

/-- A `DEREF` through `p` at offset `0` among the atoms: a `load` or a `touch`. -/
def derefAt (as : List Atom) (p : V) : Bool := as.any fun
  | .load _ p' 0 => decide (p' = p)
  | .touch _ p' => decide (p' = p)
  | _ => false

/-- The first product `x = a·b` among the atoms: its factors. -/
def mulOf (as : List Atom) (x : V) : Option (V × V) := as.findSome? fun
  | .mul d a b => if d = x then some (a, b) else none
  | _ => none

/-- **A bit's power** `x = 1 + b·w` (the first sum of `x` among the atoms), `b·b = b` and `w = 1 + g^m`
constants among them: `x = g^(m·b)`, at most `m`. -/
noncomputable def bitPow (as : List Atom) (x : V) : Option ℕ :=
  as.findSome? fun
    | .add d o y => if d = x ∧ Res.constOf as o = some 1 then
        match mulOf as y with
        | some (b, w) => if Atom.mul b b b ∈ as then (Res.constOf as w).bind fun c ↦ Res.powOf (c + 1)
          else none
        | none => none
      else none
    | _ => none

/-- **An exponent's bound** (`addr`, at most `M`, fuel `f`): `x = g^e`, `e ≤ M`, from atoms on every returning
path: a `DEREF` through `x` at offset `0` (an address of a memory of at most `2^28` words), a product of two
such values (the bounds' sum), a bit's power (`bitPow`), or a constant power of `g`. -/
noncomputable def expM (as : List Atom) : ℕ → V → Option ℕ
  | 0, _ => none
  | f + 1, x => if derefAt as x then some (2 ^ 28 - 1) else
      match mulOf as x with
      | some (a, b) => (expM as f a).bind fun ma ↦ (expM as f b).map (ma + ·)
      | none => match bitPow as x with
        | some m => some m
        | none => (Res.constOf as x).bind Res.powOf

/-- The fuel of `expM` the families use. -/
def expFuel : ℕ := 6

/-- **An exponent bound of a product `Π xᵢ^aᵢ`** from the top-level atoms: `Σ aᵢ·Mᵢ` (`expM`). -/
noncomputable def topProd (as : List Atom) : List (ℕ × ℕ) → Option ℕ
  | [] => some 0
  | (x, a) :: bs => (expM as expFuel (V.n x)).bind fun M ↦ (topProd as bs).map (a * M + ·)

/-- The top-level atoms of the arm taken when `c` is nonzero (an `ite`'s second) of each top-level branch on `c`
that does not return, before the first statement that may return. -/
noncomputable def nzAtoms (c : V) : List Stmt → List Atom
  | [] => []
  | s :: ss => (match s with
      | .ite c' _ n => if c' = c ∧ Memory.noRetR s = true then Res.topAtoms n else []
      | _ => []) ++ (if Memory.noRetR s = true then nzAtoms c ss else [])

/-- `nzAtoms`' of the arm taken when `c` is zero (an `ite`'s first). -/
noncomputable def zAtoms (c : V) : List Stmt → List Atom
  | [] => []
  | s :: ss => (match s with
      | .ite c' z _ => if c' = c ∧ Memory.noRetR s = true then Res.topAtoms z else []
      | _ => []) ++ (if Memory.noRetR s = true then zAtoms c ss else [])

/-- The top-level atoms and those of the arms the branch conditions `cs` take (`zAtoms`, `nzAtoms`). -/
noncomputable def condAtoms (fn : Fn) (cs : List CCond) : List Atom :=
  Res.topAtoms fn.body ++ cs.flatMap fun
    | .zero c => zAtoms (V.n c) fn.body
    | .nonzero c => nzAtoms (V.n c) fn.body
    | _ => []

/-- **`g^j` below `Π xᵢ^aᵢ·g^off`** (`negFam`), `k` a branch condition: `k = x + o` among the atoms the conditions give
(`condAtoms`), `o` the constant `1` (so `x ≠ 1` where `k ≠ 0`), `x` among the bases, `j ≤ off`, the product's bound
`topProd` with `off` below `2^62`. -/
noncomputable def nzLo (fn : Fn) (k j : ℕ) (cs : List CCond) (c : CCell) : Bool :=
  decide (j ≤ c.off) && (topProd (Res.topAtoms fn.body) c.bases).any (fun M ↦ decide (M + c.off < capE)) &&
  (condAtoms fn cs).any fun
    | .add d x o => decide (d = V.n k) && decide (Res.constOf (condAtoms fn cs) o = some 1) &&
        c.bases.any fun p ↦ decide (V.n p.1 = x) && decide (0 < p.2)
    | _ => false

/-- `g⁻¹`: `w·g = 1`. -/
noncomputable def invG (w : E) : Bool := decide (w * ofK (addressOfIndex 1) = 1)

/-- **`x·v·g^off` below `g^n`** (`negFam`), `k` a branch condition: `v` the constant `g⁻¹` of the arm taken when `k`
is nonzero (`nzAtoms`), `x` range checked, `k = y + w` and `y = x·w`, `w` the constant `g^off` (so `x ≠ 1` there), `y`
range checked below `g^(n + 1)`. -/
noncomputable def negPair (fn : Fn) (k x v off n : ℕ) : Bool :=
  decide (off < 2 ^ 33) && (Res.rcBound (Res.topAtoms fn.body) (V.n x)).isSome &&
  (nzAtoms (V.n k) fn.body).any (fun
    | .const d w => decide (d = V.n v) && invG w
    | _ => false) &&
  (Res.topAtoms fn.body).any fun
    | .add d y o => decide (d = V.n k) && (Res.topAtoms fn.body).any (fun
        | .mul y' x' b => decide (y' = y) && decide (x' = V.n x) &&
          (match Res.constOf (Res.topAtoms fn.body) o, Res.constOf (Res.topAtoms fn.body) b with
          | some w, some w' => decide (w = w') && decide (w = ofK (addressOfIndex off))
          | _, _ => false) &&
          (match Res.rcBound (Res.topAtoms fn.body) y with
          | some N => decide (N ≤ n + 1)
          | none => false)
        | _ => false)
    | _ => false

/-- **An exponent bound of `x` in the arm `k ≠ 0` takes** (`nzAtoms`): `x = g^e`, `e ≤ M`, `x` range checked there
against a constant `g^M` (`Res.rcBound`), or `M` the bound `expM` reads off the arm's atoms. -/
noncomputable def armM (fn : Fn) (k x : ℕ) : Option ℕ :=
  match Res.rcBound (nzAtoms (V.n k) fn.body) (V.n x) with
  | some N => some (N - 1)
  | none => expM (nzAtoms (V.n k) fn.body) expFuel (V.n x)

/-- **An exponent bound of a product `Π xᵢ^aᵢ`** in the arm `k ≠ 0` takes: `Σ aᵢ·Mᵢ` (`armM`). -/
noncomputable def armProd (fn : Fn) (k : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => some 0
  | (x, a) :: bs => (armM fn k x).bind fun M ↦ (armProd fn k bs).map (a * M + ·)

/-- **The `neg` family**, under a branch condition `k ≠ 0`: `e(x·v·g^off) < n` (`negPair`, either base first), and
`e(x) < n`, `e(Π xᵢ^aᵢ·g^off) < n` from the arm `k ≠ 0` takes (`armM`, `armProd`). -/
noncomputable def negFam (fn : Fn) (cs : List CCond) : CRes → Bool
  | .lt (.mono c) (.num n) => decide (n < capE) && cs.any fun
      | .nonzero k => (match c.bases with
        | [(a, 1), (b, 1)] => negPair fn k a b c.off n || negPair fn k b a c.off n
        | _ => false) || (armProd fn k c.bases).any (· + c.off < n)
      | _ => false
  | .lt (.val x) (.num n) => decide (n < capE) && cs.any fun
      | .nonzero k => (armM fn k x).any (· < n)
      | _ => false
  | .lt (.num j) (.mono c) => cs.any fun
      | .nonzero k => nzLo fn k j cs c
      | _ => false
  | .lt (.num j) (.val x) => cs.any fun
      | .nonzero k => nzLo fn k j cs ⟨[(x, 1)], 0⟩
      | _ => false
  | _ => false

/-- **`e(x) < e(p)` from atoms**: `x` range checked against `k`, `p = k·w`, `w` the constant `g`. -/
def rcGen (as : List Atom) (x p : ℕ) : Bool :=
  as.any fun
    | .rangeCheck x' _ _ _ k => decide (x' = V.n x) && as.any fun
        | .mul p' k' w => decide (p' = V.n p) && decide (k' = k) &&
            (match Res.constOf as w with
            | some w' => decide (w' = ofK (addressOfIndex 1))
            | none => false)
        | _ => false
    | _ => false

/-- **The `path` family**, under branch conditions `cs`: `e(x) < e(p)`, `x` range checked against `p·g⁻¹` among the
atoms of the path the conditions name, in their order or reversed (`rcGen`). -/
def pathRc (fn : Fn) (cs : List CCond) : CRes → Bool
  | .lt (.val x) (.val p) => [cs, cs.reverse].any fun g ↦ match condPath g with
      | some q => rcGen (Res.pathAtoms fn.body q) x p
      | none => false
  | _ => false

/-- **A residual of a family**, read off the function's code and the frame cells `xc` known to hold powers of
`g`, of `np` parameters: an exponent bound of a value range checked (`rc`) or a selector (`sel`, also of its
word times a constant power of `g`) on every returning path, of a parameter an entry run bounds and the
quotient of two addresses the path dereferences (`exp`, a bound `≥ 2^28`), or such a residual under branch
conditions. -/
noncomputable def resFam (fn : Fn) (as : List Atom) (xc : List ℕ) : CRes → Bool
  | .lt (.val x) (.num n) => decide (n < capE) &&
      ((match Res.rcBound as (V.n x) with
        | some N => decide (N ≤ n)
        | none => false) ||
        ((Res.topSels fn.body).any fun p ↦ decide (p.1 = V.n x) && decide (p.2 ≤ n)) ||
        (decide (2 ^ 28 ≤ n) && decide (x < fn.params.length) && xc.contains (2 + x) &&
          expDiff as (V.n x)) ||
        (expM as expFuel (V.n x)).any (· < n))
  | .lt (.val x) (.mono c) => match c.bases, c.off with
    | [(p, 1)], 1 => as.any fun
        | .rangeCheck x' _ _ _ k => decide (x' = V.n x) && decide (k = V.n p)
        | _ => false
    | _, _ => false
  | .lt (.val x) (.val p) => as.any fun
      | .rangeCheck x' _ _ _ k => decide (x' = V.n x) && as.any fun
          | .mul k' p' w => decide (k' = k) && decide (p' = V.n p) &&
              (match Res.constOf as w with
              | some w' => invG w'
              | none => false)
          | _ => false
      | _ => false
  | .lt (.mono c) (.num n) => (match c.bases with
    | [(x, 1)] => decide (n < capE) &&
        ((Res.topSels fn.body).any (fun p ↦ decide (p.1 = V.n x) && decide (p.2 + c.off ≤ n)) ||
          match Res.rcBound as (V.n x) with
          | some N => decide (N + c.off ≤ n)
          | none => false)
    | _ => false) || (decide (n < capE) && (topProd as c.bases).any (· + c.off < n))
  | .lt (.num j) (.mono c) => match c.bases with
    | [(x, 1)] => decide (j < c.off) &&
        (Res.topSels fn.body).any fun p ↦ decide (p.1 = V.n x) && decide (p.2 + c.off < capE)
    | _ => false
  | .subR q r => subRC q r || subRCm q r
  | .under cs r => resFam fn as xc r || negFam fn cs r || pathRc fn cs r
  | _ => false

/-! ## The values a residual names -/

def CCond.vals : CCond → List ℕ
  | .arm x _ => [x]
  | .zero c => [c]
  | .nonzero c => [c]

/-- **The value numbers a residual names.** -/
def CRes.vals : CRes → List ℕ
  | .lt a b => a.vals ++ b.vals
  | .nz _ => []
  | .sub c r => c.vals ++ r.vals
  | .subR q r => q.vals ++ r.vals
  | .under g r => g.flatMap CCond.vals ++ r.vals
  | .subP c cs => c.vals ++ cs.flatMap CCell.vals

theorem valW_vals {w w' : ℕ → E} {c : CCell} (h : ∀ k ∈ c.vals, w' k = w k) : c.valW w' = c.valW w :=
  valW_congr fun b hb ↦ h b.1 (List.mem_map.mpr ⟨b, hb, rfl⟩)

theorem runSet_vals {w w' : ℕ → E} {r : CRun} (h : ∀ k ∈ r.vals, w' k = w k) (x : K) :
    r.Set w' x ↔ r.Set w x := by
  simp only [CRun.vals, List.mem_append] at h
  exact runSet_congr (valW_vals fun k hk ↦ h k (Or.inl (Or.inl hk)))
    (valW_vals fun k hk ↦ h k (Or.inl (Or.inr (by rwa [idxC_vals] at hk))))
    (valW_vals fun k hk ↦ h k (Or.inr (by rwa [idxC_vals] at hk)))

/-- **A residual's truth depends only on the values it names.** -/
theorem CRes.holds_congr {σ σ' : Val} : ∀ {r : CRes}, (∀ k ∈ r.vals, σ' (V.n k) = σ (V.n k)) →
    (r.Holds σ' ↔ r.Holds σ)
  | .lt a b, h => by
    simp only [CRes.vals, List.mem_append] at h
    show LtF _ _ _ ↔ LtF _ _ _
    unfold LtF
    rw [valW_vals (w := vw σ) (w' := vw σ') (c := idxC a) fun k hk ↦ h k (Or.inl (by rwa [idxC_vals] at hk)),
      valW_vals (w := vw σ) (w' := vw σ') (c := idxC b) fun k hk ↦ h k (Or.inr (by rwa [idxC_vals] at hk))]
  | .nz _, _ => Iff.rfl
  | .sub c r, h => by
    simp only [CRes.vals, List.mem_append] at h
    show r.Set (vw σ') (c.addrW (vw σ')) ↔ r.Set (vw σ) (c.addrW (vw σ))
    unfold CCell.addrW
    rw [valW_vals (w := vw σ) (w' := vw σ') fun k hk ↦ h k (Or.inl hk)]
    exact runSet_vals (fun k hk ↦ h k (Or.inr hk)) _
  | .subR q r, h => by
    simp only [CRes.vals, List.mem_append] at h
    show (∀ x, q.Set (vw σ') x → r.Set (vw σ') x) ↔ (∀ x, q.Set (vw σ) x → r.Set (vw σ) x)
    have h1 := runSet_vals (w := vw σ) (w' := vw σ') (r := q) (fun k hk ↦ h k (Or.inl hk))
    have h2 := runSet_vals (w := vw σ) (w' := vw σ') (r := r) (fun k hk ↦ h k (Or.inr hk))
    exact forall_congr' fun x ↦ imp_congr (h1 x) (h2 x)
  | .under g r, h => by
    simp only [CRes.vals, List.mem_append, List.mem_flatMap] at h
    have hg : ∀ c ∈ g, (c.Holds σ' ↔ c.Holds σ) := fun c hc ↦ by
      cases c <;> simp only [CCond.Holds] <;>
        rw [h _ (Or.inl ⟨_, hc, by simp [CCond.vals]⟩)]
    show ((∀ c ∈ g, c.Holds σ') → r.Holds σ') ↔ ((∀ c ∈ g, c.Holds σ) → r.Holds σ)
    rw [CRes.holds_congr fun k hk ↦ h k (Or.inr hk)]
    constructor
    · exact fun h1 h2 ↦ h1 fun c hc ↦ (hg c hc).mpr (h2 c hc)
    · exact fun h1 h2 ↦ h1 fun c hc ↦ (hg c hc).mp (h2 c hc)
  | .subP c cs, h => by
    simp only [CRes.vals, List.mem_append, List.mem_flatMap] at h
    show (∃ c' ∈ cs, c.addrW (vw σ') = c'.addrW (vw σ')) ↔ (∃ c' ∈ cs, c.addrW (vw σ) = c'.addrW (vw σ))
    unfold CCell.addrW
    rw [valW_vals (w := vw σ) (w' := vw σ') fun k hk ↦ h k (Or.inl hk)]
    constructor
    · rintro ⟨c', hc', he⟩
      exact ⟨c', hc', by rwa [valW_vals (w := vw σ) (w' := vw σ') fun k hk ↦ h k (Or.inr ⟨c', hc', hk⟩)] at he⟩
    · rintro ⟨c', hc', he⟩
      exact ⟨c', hc', by rwa [valW_vals (w := vw σ) (w' := vw σ') fun k hk ↦ h k (Or.inr ⟨c', hc', hk⟩)]⟩

/-! ## The ghost family -/

/-- A ghost family specialization's `(k, slot, gap, stride, limit, links)` (`FnReg.mlLoops`). -/
def mlK (fn : Fn) : Option (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := FnReg.mlLoops.lookup fn.id

/-- **A cell past the slots before it**: `[slot]·Π_{i ≤ jj}[gap + stride·i]·g^(S jj+d)`, `jj < m`, `S = slotStride`,
`d < S`. -/
def walkCell (m slot gap stride : ℕ) (c : CCell) : Bool :=
  Nat.blt (c.off / slotStride) m && decide (c.bases = (slot, 1) ::
    (List.range (c.off / slotStride + 1)).map fun i ↦ (gap + stride * i, 1))

/-- **A ghost family specialization's read in claim `jj`'s slot of its caller's table** (`ml`): the cell
`[slot]·Π_{i ≤ jj}[gap + stride·i]·g^(S jj+d)`, `jj < k`, `S = slotStride` (`walkCell`), a cell of the run
`[ghost₀]·g^(S j+d)`, `j` below the exponent of the parameter `limit`. -/
def mlSub (fn : Fn) : CRes → Bool
  | .sub c q => (mlK fn).any fun p ↦ walkCell p.1 p.2.1 p.2.2.1 p.2.2.2.1 c &&
      decide (q = ⟨⟨[(GB, 1)], c.off % slotStride⟩, slotStride, .num 0, .val p.2.2.2.2.1⟩)
  | _ => false

/-! ## The proof stream's cursor loops -/

/-- **The loops reading the proof stream past a cursor** (`st`): `(name, D, v, S)`, a loop whose caller's cell `D`
holds the stream, whose body loads the cursor `v`, reading at most `S` words past it an iteration; each its function's
own (`FnReg.stLoops`). -/
def stLoops : List (FnId × ℕ × ℕ × ℕ) := FnReg.stLoops

/-- A stream-cursor loop's `(D, v, S)`. -/
def stK (fn : Fn) : Option (ℕ × ℕ × ℕ) := stLoops.lookup fn.id

/-- **A read past a stream cursor** (`st`): the cell `[v]·g^c`, `c < S`, a cell of the run `[ghost₀]·[0, 4096)` (its
ghost the caller's stream). -/
def stSub (fn : Fn) : CRes → Bool
  | .sub c q => (stK fn).any fun p ↦ decide (c.bases = [(p.2.1, 1)]) && Nat.blt c.off p.2.2 &&
      decide (q = ⟨⟨[(GB, 1)], 0⟩, 1, .num 0, .num 4096⟩)
  | _ => false

/-! ## Passed streams

A function may read a run `[M]·[0, L)` whose base `M` no cell of its own holds and no parameter reaches: a word of a
function above it, the one that hinted the run (the leanPCS verifier's stream, a value of `lean_pcs_open` that the levels
read through a cursor loaded from a record). It is a ghost word like the others, the last one, after the own parameter
words', and the run over it is a precondition of the heap signature: each caller names the word by a monomial of its
certificate (`HCert.gargs`), the function that owns the stream by its value (`lkSrcK`), a function with a passed stream
by its own last ghost (`EndExec.linkB`), and its heap check has the run written at the call. -/

/-- **The functions with a passed stream** (`lk`): `(f, L)`, the run `[0, L)` at the word its callers pass down, over
its last ghost slot; each its function's own (`FnReg.lkLoops`). -/
def lkK (fn : Fn) : Option ℕ := FnReg.lkLoops.lookup fn.id

/-- **The functions that own a stream they pass down** (`FnReg.lkSrc`): `(f, v)`, the value `V.n v` of `f`'s body is
the word `f` names as the passed stream of the functions it calls. -/
def lkSrcK (fn : Fn) : Option ℕ := FnReg.lkSrc.lookup fn.id

/-! ## The callees over a caller's claim table -/

/-- **The callees over a caller's claim table** (`cm`): how they name the slots they read, the caller's cells linked
(`FnReg.cmLoops`). -/
def cmK (fn : Fn) : Option (CmReads × List ℕ) := FnReg.cmLoops.lookup fn.id

/-- **A cell in a slot a callee names** (`CmReads`): past the slots before it (`walkCell`), or in the slot at one of the
offsets listed. -/
def cmCell : CmReads → CCell → Bool
  | .walk m slot gap stride, c => walkCell m slot gap stride c
  | .idx ent offs, c => Nat.blt c.off slotStride && match c.bases with
    | [(e, 1), (o, 1)] => Nat.beq e ent && offs.any (Nat.beq o)
    | _ => false

/-- **A callee's read in a slot of its caller's table** (`cm`): a cell `cmCell` names, a cell of the run
`[ghost₀]·g^(S j+d)`, `S = slotStride`, `j` below the exponent of `ghost₁` (its caller's `limit`); and that exponent's
existence. -/
def cmSub (fn : Fn) : CRes → Bool
  | .sub c q => (cmK fn).any fun p ↦ cmCell p.1 c &&
      decide (q = ⟨⟨[(GB, 1)], c.off % slotStride⟩, slotStride, .num 0, .val (GB + 1)⟩)
  | .lt a b => (cmK fn).isSome && decide (a = .num 0) && decide (b = .val (GB + 1))
  | _ => false

theorem cmSub_none {fn : Fn} (h : cmK fn = none) (x : CRes) : cmSub fn x = false := by
  unfold cmSub
  split <;> simp [h]

/-! ## The instance's exponent and dimension facts -/

/-- The pointer and offset of the first `load` of `x` among the atoms. -/
def ldOf (as : List Atom) (x : V) : Option (V × ℕ) :=
  as.findSome? fun
    | .load d p k => bif decide (d = x) then some (p, k) else none
    | _ => none

/-- **A top-level `load` of `x` through `p` at offset `k`** among the atoms: the first one (one scan per value, which
the kernel shares between a function's residuals). -/
def loadAt (as : List Atom) (x p : V) (k : ℕ) : Bool :=
  decide (ldOf as x = some (p, k))

/-- **The exponent fact of a value** (`Res.expFacts`): `x` a listed parameter of `fn` (offset `none`), or the word a
top-level `load` reads at a listed parameter's `[p]·g^k` (offset `some k`); the fact's bound. -/
noncomputable def expQ1 (fn : Fn) (as : List Atom) (x : V) : Option ℕ :=
  Res.expFacts.findSome? fun c ↦ if c.1 == fn.id then
    match fn.params[c.2.1]?, c.2.2.1 with
    | some p, none => if p = x then some c.2.2.2 else none
    | some p, some k => if loadAt as x p k then some c.2.2.2 else none
    | none, _ => none
  else none

/-- **The exponent fact of a listed value** (`FnReg.expVals`, each its function's own): its bound. -/
def expVal (fn : Fn) (x : V) : Option ℕ :=
  FnReg.expVals.findSome? fun c ↦ bif c.1 == fn.id && decide (x = V.n c.2.1) then some c.2.2 else none

/-- **The exponent fact of a value**: `expQ1`, or a listed value's (`expVal`). -/
noncomputable def expQ0 (fn : Fn) (as : List Atom) (x : V) : Option ℕ :=
  match expQ1 fn as x with
  | some b => some b
  | none => expVal fn x

/-- **The exponent fact of a value, of a top-level product** `x = a·w` of a value `a` of one (`expQ0`) and a
constant `g^c` (the bound, plus `c`), or of a top-level copy of such a value. -/
noncomputable def expQB (fn : Fn) (as : List Atom) (x : V) : Option ℕ :=
  match expQ0 fn as x with
  | some b => some b
  | none => as.findSome? fun
    | .mul d a w => if d = x then
        match expQ0 fn as a, (Res.constOf as w).bind Res.powOf with
        | some b, some c => some (b + c)
        | _, _ => none
      else none
    | .copy d a => if d = x then expQ0 fn as a else none
    | _ => none

/-- **A dimension fact's pair** (`Res.dimFacts`): `x` the word a top-level `load` reads at the base parameter's
`[kb]·g^j`, `p` the bound parameter, `(j, c)` one of the pairs, `t < c + u`, `u < 2^33`. -/
noncomputable def dimLt (fn : Fn) (as : List Atom) (x : V) (t : ℕ) (p : V) (u : ℕ) : Bool :=
  decide (u < 2 ^ 33) && Res.dimFacts.any fun c ↦ c.1 == fn.id &&
    match fn.params[c.2.1]?, fn.params[c.2.2.1]? with
    | some kb, some gb => decide (gb = p) &&
        c.2.2.2.any fun q ↦ loadAt as x kb q.1 && decide (t < q.2 + u)
    | _, _ => false

/-- **The residuals of the instance's exponent and dimension facts** (`expQ`, `dim`; `Res.expFacts`,
`Res.dimFacts`): a value of an exponent fact (`expQB`), times `g^c`, below
a constant, or a constant `g^k`, `k < c`, below it times `g^c`; a word of a dimension fact times `g^t` below its
bound parameter times `g^u` (`dimLt`); either under branch conditions. -/
noncomputable def resQ (fn : Fn) (as : List Atom) : CRes → Bool
  | .lt (.val x) (.num n) => decide (n < capE) && (expQB fn as (V.n x)).any (· ≤ n)
  | .lt (.mono c) (.num n) => match c.bases with
    | [(x, 1)] => decide (n < capE) && (expQB fn as (V.n x)).any (· + c.off ≤ n)
    | _ => false
  | .lt (.num k) (.mono c) => match c.bases with
    | [(x, 1)] => decide (k < c.off) && (expQB fn as (V.n x)).any (· + c.off < capE)
    | _ => false
  | .lt (.val x) (.mono c) => match c.bases with
    | [(p, 1)] => dimLt fn as (V.n x) 0 (V.n p) c.off
    | _ => false
  | .lt (.mono a) (.mono c) => match a.bases, c.bases with
    | [(x, 1)], [(p, 1)] => dimLt fn as (V.n x) a.off (V.n p) c.off
    | _, _ => false
  | .under _ r => resQ fn as r
  | _ => false

/-! ## Split `g`-powers -/

/-- **A function's `g`-power split from hinted bits** (`split`): `n = q^S·r`, on every returning path the monomial `q`
naming `g^a`, the selector `rv` and the monomial `r` naming `g^b`, `a < A`, `b < S`. -/
structure SplitC where
  q : List (ℕ × ℕ)
  r : List (ℕ × ℕ)
  rv : ℕ
  n : ℕ
  S : ℕ
  A : ℕ

/-- A monomial's bases to the `k`-th power. -/
def powB (k : ℕ) (bs : List (ℕ × ℕ)) : List (ℕ × ℕ) := bs.map fun p ↦ (p.1, k * p.2)

/-- **The residuals a split gives**, under the branch conditions `cs`: the exponent of `q·g^c`, `q^S·g^c` or `r·g^c`
below a constant past its largest; `q^S·g^c` below `n` under the arm `j > c` of `rv`; the stride-`S` run
`[b]·g^i·g^(S·[0, e(q)))`, `i < S`, inside `[b]·[0, e(n))`. -/
def splitRes (sp : SplitC) (cs : List CCond) : CRes → Bool
  | .lt (.mono c) (.num N) => decide (N < capE) &&
      ((decide (c.bases = sp.q) && decide (sp.A - 1 + c.off < N)) ||
        (decide (c.bases = powB sp.S sp.q) && decide (sp.S * (sp.A - 1) + c.off < N)) ||
        (decide (c.bases = sp.r) && decide (sp.S - 1 + c.off < N)))
  | .lt (.mono c) (.val n) => decide (n = sp.n) && decide (c.bases = powB sp.S sp.q) &&
      cs.any fun
        | .arm x j => decide (x = sp.rv) && decide (c.off < j) && decide (j < capE)
        | _ => false
  | .subR q r => decide (q.stride = sp.S) && decide (q.lo = .num 0) && decide (q.hi = .mono ⟨sp.q, 0⟩) &&
      decide (q.base.off < sp.S) && decide (r = ⟨⟨q.base.bases, 0⟩, 1, .num 0, .val sp.n⟩)
  | .under cs' r => splitRes sp (cs ++ cs') r
  | _ => false

/-! ## A range-checked index, `certify_placement`'s order, `verify_sub`'s exponents -/

/-- **`[B]·[J]·g^o` one of the points `[B]·g^(o + t)`, `t < N`**, `J` range checked below `g^N` at the top level
(`Res.rcBound`, `N ≤ 64`). -/
noncomputable def rcPtsAt (as : List Atom) (B J o : ℕ) (cs : List CCell) : Bool :=
  match Res.rcBound as (V.n J) with
  | some N => decide (N ≤ 64) && (List.range N).all fun t ↦ cs.contains ⟨[(B, 1)], o + t⟩
  | none => false

/-- **A cell at a range-checked index among the points it can be** (`rcPtsAt`, either base the index). -/
noncomputable def rcPts (as : List Atom) : CRes → Bool
  | .subP c cs => match c.bases with
    | [(a, 1), (b, 1)] => rcPtsAt as a b c.off cs || rcPtsAt as b a c.off cs
    | _ => false
  | _ => false

/-- The value `p` the first top-level `load x p 0` reads `x` through. -/
def ldAt (as : List Atom) (x : ℕ) : Option ℕ := as.findSome? fun
  | .load v p 0 => match vnum v, vnum p with
    | some x', some p' => bif Nat.beq x' x then some p' else none
    | _, _ => none
  | _ => none

/-- The factors `(a, b)` of the first top-level `mul p a b`. -/
def mulAt (as : List Atom) (p : ℕ) : Option (ℕ × ℕ) := as.findSome? fun
  | .mul d a b => match vnum d, vnum a, vnum b with
    | some p', some a', some b' => bif Nat.beq p' p then some (a', b') else none
    | _, _, _ => none
  | _ => none

/-- The value `c` the first top-level `load c T t` stores at `T·g^t`. -/
def stAt (as : List Atom) (T t : ℕ) : Option ℕ := as.findSome? fun
  | .load v p o => match vnum v, vnum p with
    | some c, some T' => bif Nat.beq T' T && Nat.beq o t then some c else none
    | _, _ => none
  | _ => none

/-- **A table read** (`rcTab`): `x` loaded at offset `0` through a top-level product `T·J`, `J` range checked below
`g^N`: `(T, J, N)`. -/
noncomputable def tabOf (as : List Atom) (x : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (ldAt as x).bind fun p ↦ (mulAt as p).bind fun tj ↦ (Res.rcBound as (V.n tj.2)).map fun N ↦ (tj.1, tj.2, N)

/-- **A table's row `t`**: the exponent `k` of the top-level constant `g^k` a top-level `load` stores at `T·g^t`. -/
noncomputable def tabK (as : List Atom) (T t : ℕ) : Option ℕ :=
  (stAt as T t).bind fun c ↦ (Res.constOf as (V.n c)).bind Res.powOf1

/-- An index's exponent, each value's exponent `ev` gives, constants as they are. -/
def tabEv (ev : ℕ → Option ℕ) : CIdx → Option ℕ
  | .num n => some n
  | .val v => ev v
  | .mono c => c.bases.foldr (fun b acc ↦ acc.bind fun a ↦ (ev b.1).map (b.2 * · + a)) (some c.off)

/-- **The exponents at a table's row `t`** over the index `J`: `J`'s is `t`, a table read over `J` (`tabOf`) the
row's entry of its table (`tabK`). -/
noncomputable def tabRowEv (as : List Atom) (J t v : ℕ) : Option ℕ :=
  bif Nat.beq v J then some t else match tabOf as v with
    | some (T, J', _) => bif Nat.beq J' J then tabK as T t else none
    | none => none

/-- **A range-checked table read's order** (`rcTab`): an order over table reads of one index (`tabOf`), the index and
constants, at every row of the first read's table (`tabRowEv`), either under branch conditions
(`EndExec.rcTab_inst`). -/
noncomputable def rcTab (as : List Atom) : CRes → Bool
  | .lt a b => (a.vals ++ b.vals).any fun x ↦ match tabOf as x with
    | some (_, J, N) => (List.range N).all fun t ↦
      match tabEv (tabRowEv as J t) a, tabEv (tabRowEv as J t) b with
      | some u, some v => decide (u < v) && decide (v < capE)
      | _, _ => false
    | none => false
  | .under _ r => rcTab as r
  | _ => false

end

end LeanVM.Guest.CoreMode

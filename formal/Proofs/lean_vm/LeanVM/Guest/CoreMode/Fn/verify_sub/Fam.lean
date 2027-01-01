/-
  LeanVM.Guest.CoreMode.Fn.verify_sub.Fam

  `verify_sub`'s own residual families (`CoreMode/FnReg.lean`): its exponent family.
-/

module

public meta import LeanVM.Guest.CoreRef
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.HeapCSig

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **`verify_sub`'s values' exponent bounds** `(v, lo, hi)`: the tables' log-heights `dims[1..6]` (`kb[2..7]`,
`tau_keccak_g` the keccak table's again), the bus depth `g_bus_mu`, the table sumcheck's depth `g_zc_n`, the stack's
log `gmv` and less `20`, `size_sel`, and `s17#2`, the memory's log less one (`g_log_mem = s17#2·g`, `kb[1]`). -/
def vsPows : List (ℕ × ℕ × ℕ) :=
  [(val% «verify_sub» "kb[2]", 0, 30), (val% «verify_sub» "kb[3]", 0, 30), (val% «verify_sub» "kb[4]", 0, 30),
    (val% «verify_sub» "kb[5]", 0, 30), (val% «verify_sub» "kb[6]", 0, 30), (val% «verify_sub» "kb[7]", 9, 25),
    (val% «verify_sub» "tau_keccak_g", 9, 25),
    (val% «verify_sub» "g_bus_mu", 20, 33), (val% «verify_sub» "g_zc_n", 9, 33),
    (val% «verify_sub» "gmv", 20, 32), (val% «verify_sub» "size_sel", 0, 12),
    (val% «verify_sub» "s17#2", 0, 29)]

/-- `verify_sub`'s products naming one of its values: `size_sel = gmv·size_sel~0`. -/
def vsMuls : List ((ℕ × ℕ) × ℕ) := [((val% «verify_sub» "gmv", val% «verify_sub» "size_sel~0"), val% «verify_sub» "size_sel")]

/-- `verify_sub`'s orders `e(x) ≤ e(y) + c`. -/
def vsLes : List (ℕ × ℕ × ℕ) :=
  [(val% «verify_sub» "kb[7]", val% «verify_sub» "g_zc_n", 0), (val% «verify_sub» "tau_keccak_g", val% «verify_sub» "g_zc_n", 0),
    (val% «verify_sub» "gmv", val% «verify_sub» "size_sel", 20)]

/-- The words a cursor's reads may go past it: the claims' values, the longest list read at one. -/
abbrev vsCursRoom : ℕ := guest_const% N_CLAIMS

/-- `verify_sub`'s cursors in its stream `[stream]·[0, 4096)`, each with room for `vsCursRoom` words. -/
def vsCurs : List ℕ :=
  [val% «verify_sub» "cursor@1", val% «verify_sub» "cursor@2", val% «verify_sub» "cursor@3"]

/-- **An index as `verify_sub`'s value times `g^c`**: the value (a product of `vsMuls` naming it) and `c`. -/
def vsBase : CIdx → Option (ℕ × ℕ)
  | .num _ => none
  | .val x => some (x, 0)
  | .mono c => match c.bases with
    | [(x, 1)] => some (x, c.off)
    | [(a, 1), (b, 1)] => (vsMuls.lookup (a, b)).map fun x ↦ (x, c.off)
    | _ => none

/-- An index's exponent bounds by `vsPows`. -/
def vsIv (i : CIdx) : Option (ℕ × ℕ) :=
  match i with
  | .num n => some (n, n)
  | _ => (vsBase i).bind fun p ↦ (vsPows.lookup p.1).map fun b ↦ (b.1 + p.2, b.2 + p.2)

/-- **An order of `verify_sub`'s exponents** its bounds or orders decide. -/
def vsLt (a b : CIdx) : Bool :=
  match vsIv a, vsIv b with
  | some (_, ha), some (lb, hb) => decide (ha < capE) && decide (hb < capE) && (decide (ha < lb) ||
      match vsBase a, vsBase b with
      | some (x, ca), some (y, cb) => vsLes.any fun l ↦ decide (l.1 = x ∧ l.2.1 = y ∧ ca + l.2.2 < cb)
      | _, _ => false)
  | _, _ => false

/-- A run's base past its cursor: a cursor of `vsCurs` alone (`0`), or times `y^e`, `y` of `vsPows` (`e` times its
bound). -/
def vsExt : List (ℕ × ℕ) → Option ℕ
  | [(x, a)] => if vsCurs.contains x && a == 1 then some 0 else none
  | [(x, a), (y, e)] =>
    if vsCurs.contains x && a == 1 then (vsPows.lookup y).map fun b ↦ e * b.2
    else if vsCurs.contains y && e == 1 then (vsPows.lookup x).map fun b ↦ a * b.2
    else none
  | _ => none

/-- A run's upper bound's largest exponent: a constant, or a value's bound in `vsPows`. -/
def vsTop : CIdx → Option ℕ
  | .num h => if h < capE then some h else none
  | .val t => (vsPows.lookup t).map (·.2)
  | .mono _ => none

/-- **A run past a cursor** `x·y^e·g^o·g^(S·[lo, hi))` (`vsExt`, `vsTop`): its last index past the cursor at most
`o + e·b_y + S·(b_hi - 1)`. -/
def vsRoom (q : CRun) : Option ℕ :=
  (vsExt q.base.bases).bind fun t ↦ (vsTop q.hi).map fun H ↦ q.base.off + t + q.stride * (H - 1)

/-- **`verify_sub`'s exponent family**: an order its bounds decide (`vsLt`), a read less than `vsCursRoom` words past a
cursor inside its stream, a run within `vsCursRoom` words past a cursor inside it (`vsRoom`), each under branch
conditions too (`EndExec.vsExp_inst`). -/
def vsExp (fn : Fn) : CRes → Bool
  | .lt a b => fn.id == fn_idx% «verify_sub» && vsLt a b
  | .sub c q => fn.id == fn_idx% «verify_sub» && decide (q = ⟨⟨[(val% «verify_sub» "stream", 1)], 0⟩, 1, .num 0, .num 4096⟩) &&
      (match c.bases with
        | [(x, 1)] => vsCurs.contains x
        | _ => false) && decide (c.off < vsCursRoom)
  | .subR q r => fn.id == fn_idx% «verify_sub» &&
      decide (r = ⟨⟨[(val% «verify_sub» "stream", 1)], 0⟩, 1, .num 0, .num 4096⟩) && (vsRoom q).any (· < vsCursRoom)
  | .under _ r => vsExp fn r
  | _ => false

end

end LeanVM.Guest.CoreMode

namespace LeanVM.Guest.CoreMode.Own.verify_sub

open LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **Its family**: its exponent family (`vsExp`). -/
noncomputable def fams : List (FnId × (Fn → CRes → Bool)) := [(fn_idx% «verify_sub», vsExp)]

end

end LeanVM.Guest.CoreMode.Own.verify_sub

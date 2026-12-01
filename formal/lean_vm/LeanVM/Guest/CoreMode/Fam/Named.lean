/-
  LeanVM.Guest.CoreMode.Fam.Named

  One pass over a function's body keeping the values named so far and those known nonzero, each a
  set of value numbers held as the bits of a number, every atom checked against them: a load not
  designated a read stores a named value (`storeChk`), a `mul` back-solving a factor not named has
  its other factor nonzero (`mulChk`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.Spine
public import LeanVM.Core.Renumber
public import LeanVM.Core.Memory.Fresh
public import LeanVM.Core.Memory.ModedCompose

/-!
# Named and nonzero values, in one pass

`Tree.Moded` asks, of a `load` whose value is not named before it (`NamedBy`), a written cell, and
of a `mul d a b` whose factor `a` is not named before it, that `b` is nonzero (and symmetrically).
`walkL chk ss N K` walks a block from the values named `N` and known nonzero `K`: an atom is checked
by `chk N K` and then names its values (`namesB`) and makes some values known nonzero (`nzStep`: a
constant with a limb not zero, the factors of a product known nonzero, the product of factors known
nonzero); a branch's arms start from the state before it, its condition named, and the pass goes on
with the values every arm names (the intersection of their sets) and the nonzero values from before
it. A set is a number whose bit `i` stands for `V.n i` (`memB`), so a union or an intersection is
one operation on numbers. The walk is written with the recursors and raw `Nat` operations, for the
kernel.

A long body goes by runs (`chainB`), each from the values the previous run states and checked to
hold after it (`runB`); `namedC chk nz fn runs` is the pass over `fn` from its parameters and the
values `nz` (nonzero). `namedC_sound`: on a path the body returns along whose events hold, the
values `nz` nonzero, every atom passes `chk` at sets of values named before it and nonzero
(`Good`). `stores_sound` and `mulNz_sound` read it for each check.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory

@[expose] public section

/-! ## Sets of values as bits -/

/-- Bit `i` of `N`, by the raw operations. -/
def bitB (N i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight N i) 1) 1

/-- **Whether value `v` is in the set `N`**: `v` is `V.n i` and bit `i` of `N` is set. -/
def memB (N : ℕ) (v : V) : Bool :=
  V.casesOn (motive := fun _ ↦ Bool) v fun path tag idx ↦ List.casesOn (motive := fun _ ↦ Bool) path
    (Nat.rec (motive := fun _ ↦ Bool) (bitB N idx) (fun _ _ ↦ false) tag) fun _ _ ↦ false

/-- The set of value `v`: `{v}` for `V.n i`, empty for any other value. -/
def bitOf (v : V) : ℕ :=
  V.casesOn (motive := fun _ ↦ ℕ) v fun path tag idx ↦ List.casesOn (motive := fun _ ↦ ℕ) path
    (Nat.rec (motive := fun _ ↦ ℕ) (Nat.shiftLeft 1 idx) (fun _ _ ↦ 0) tag) fun _ _ ↦ 0

/-- The set of the values `vs`. -/
def bitsOf (vs : List V) : ℕ := List.rec (motive := fun _ ↦ ℕ) 0 (fun v _ ih ↦ Nat.lor (bitOf v) ih) vs

theorem bitB_eq (N i : ℕ) : bitB N i = N.testBit i := by
  have h : Nat.land (Nat.shiftRight N i) 1 = N >>> i % 2 := Nat.and_one_is_mod _
  rw [bitB, h, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (N >>> i) with h2 | h2
  · simp [h2]; rfl
  · simp [h2]

theorem memB_n (N i : ℕ) : memB N (V.n i) = N.testBit i := bitB_eq N i

/-- `memB` is a test of `V.n i`'s bit. -/
theorem memB_iff {N : ℕ} {v : V} : memB N v = true ↔ ∃ i, v = V.n i ∧ N.testBit i = true := by
  obtain ⟨path, tag, idx⟩ := v
  cases path with
  | nil =>
    cases tag with
    | zero => simp [memB, bitB_eq, V.n]
    | succ t => simp [memB, V.n]
  | cons s p => simp [memB, V.n]

theorem memB_lor (A B : ℕ) (v : V) : memB (Nat.lor A B) v = (memB A v || memB B v) := by
  obtain ⟨path, tag, idx⟩ := v
  cases path with
  | nil =>
    cases tag with
    | zero =>
      simp only [memB, bitB_eq]
      exact Nat.testBit_lor A B idx
    | succ t => rfl
  | cons s p => rfl

theorem memB_land (A B : ℕ) (v : V) : memB (Nat.land A B) v = (memB A v && memB B v) := by
  obtain ⟨path, tag, idx⟩ := v
  cases path with
  | nil =>
    cases tag with
    | zero =>
      simp only [memB, bitB_eq]
      exact Nat.testBit_land A B idx
    | succ t => rfl
  | cons s p => rfl

theorem memB_zero (v : V) : memB 0 v = false := by
  cases h : memB 0 v
  · rfl
  · obtain ⟨i, -, hi⟩ := memB_iff.mp h
    simp at hi

theorem eq_of_memB_bitOf {w v : V} (h : memB (bitOf w) v = true) : v = w := by
  obtain ⟨i, rfl, hi⟩ := memB_iff.mp h
  obtain ⟨path, tag, idx⟩ := w
  cases path with
  | nil =>
    cases tag with
    | zero =>
      have e : bitOf ⟨[], 0, idx⟩ = 2 ^ idx := by
        change 1 <<< idx = 2 ^ idx
        exact Nat.one_shiftLeft idx
      rw [e, Nat.testBit_two_pow] at hi
      simp only [decide_eq_true_eq] at hi
      subst hi
      rfl
    | succ t => change Nat.testBit 0 i = true at hi; simp at hi
  | cons s p => change Nat.testBit 0 i = true at hi; simp at hi

/-- **The set `S` holds only values of `l`.** -/
def Sub (S : ℕ) (l : List V) : Prop := ∀ v, memB S v = true → v ∈ l

theorem sub_bitOf {w : V} {l : List V} (h : w ∈ l) : Sub (bitOf w) l := fun v hv ↦ by
  rw [eq_of_memB_bitOf hv]; exact h

theorem sub_lor {A B : ℕ} {l : List V} (hA : Sub A l) (hB : Sub B l) : Sub (Nat.lor A B) l := fun v hv ↦ by
  rw [memB_lor, Bool.or_eq_true] at hv
  exact hv.elim (hA v) (hB v)

theorem sub_zero (l : List V) : Sub 0 l := fun v hv ↦ by rw [memB_zero] at hv; cases hv

theorem sub_bitsOf {vs l : List V} (h : ∀ v ∈ vs, v ∈ l) : Sub (bitsOf vs) l := by
  induction vs with
  | nil => exact sub_zero l
  | cons w vs ih =>
    exact sub_lor (sub_bitOf (h w List.mem_cons_self)) (ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv))

theorem memB_bitsOf {vs : List V} {v : V} (h : memB (bitsOf vs) v = true) : v ∈ vs :=
  sub_bitsOf (fun _ h ↦ h) v h

/-- **The set of the values an atom names** (`atomNames`), by the recursors. -/
def destB (d : Dest) : ℕ := Dest.casesOn (motive := fun _ ↦ ℕ) d bitsOf fun p _ _ ↦ bitOf p

/-- The set of the values a hint names (`hintUses`). -/
def hintB (h : Hint) : ℕ := Hint.casesOn (motive := fun _ ↦ ℕ) h
  (fun _ d ↦ destB d) (fun v _ _ d ↦ Nat.lor (bitOf v) (destB d)) (fun v _ d ↦ Nat.lor (bitOf v) (destB d))
  (fun v _ _ _ _ sc d ↦ Nat.lor (Nat.lor (bitOf v) (Option.casesOn (motive := fun _ ↦ ℕ) sc 0 bitOf)) (destB d))
  (fun v _ _ _ d ↦ Nat.lor (bitOf v) (destB d)) (fun v ds ↦ Nat.lor (bitOf v) (bitsOf ds))
  (fun b _ _ dst ↦ Nat.lor (bitOf dst) (destB b)) (fun x dst ↦ Nat.lor (bitOf x) (bitOf dst))
  (fun dst _ ↦ bitOf dst) (fun dst _ ↦ bitOf dst)

/-- The set of the values an atom names (`atomNames`). -/
def namesB (a : Atom) : ℕ := Atom.casesOn (motive := fun _ ↦ ℕ) a
  (fun d _ ↦ bitOf d) (fun d x y ↦ Nat.lor (bitOf d) (Nat.lor (bitOf x) (bitOf y)))
  (fun d x y ↦ Nat.lor (bitOf d) (Nat.lor (bitOf x) (bitOf y))) (fun d s ↦ Nat.lor (bitOf d) (bitOf s))
  (fun d p _ ↦ Nat.lor (bitOf d) (bitOf p)) (fun x y ↦ Nat.lor (bitOf x) (bitOf y))
  (fun x i p ↦ Nat.lor (bitOf x) (Nat.lor (bitOf i) (bitOf p)))
  (fun x y _ _ k ↦ Nat.lor (bitOf x) (Nat.lor (bitOf y) (bitOf k))) (fun x y ↦ Nat.lor (bitOf x) (bitOf y))
  (fun ins outs _ _ ↦ Nat.lor (bitsOf ins) (bitsOf outs)) (fun p _ ↦ bitOf p) hintB (fun _ p ↦ bitOf p)

theorem destB_sub {d : Dest} {l : List V} (h : ∀ v ∈ destUses d, v ∈ l) : Sub (destB d) l := by
  cases d with
  | stack cells => exact sub_bitsOf h
  | heap p _ _ => exact sub_bitOf (h p (by simp [destUses]))

theorem namesB_sub (a : Atom) : Sub (namesB a) (atomNames a) := by
  cases a with
  | hint h =>
    cases h with
    | digitsExp v _ _ _ _ sc d =>
      refine sub_lor (sub_lor (sub_bitOf (by simp [atomNames, atomUses, hintUses])) ?_)
        (destB_sub fun x hx ↦ by simp [atomNames, atomUses, hintUses, hx])
      cases sc with
      | none => exact sub_zero _
      | some s => exact sub_bitOf (by simp [atomNames, atomUses, hintUses])
    | limbs v ds =>
      exact sub_lor (sub_bitOf (by simp [atomNames, atomUses, hintUses]))
        (sub_bitsOf fun x hx ↦ by simp [atomNames, atomUses, hintUses, hx])
    | witness _ d => exact destB_sub fun x hx ↦ by simp [atomNames, atomUses, hintUses, hx]
    | log2Ceil b _ _ dst =>
      exact sub_lor (sub_bitOf (by simp [atomNames, atomUses, hintUses]))
        (destB_sub fun x hx ↦ by simp [atomNames, atomUses, hintUses, hx])
    | _ =>
      first
        | exact sub_bitOf (by simp [atomNames, atomUses, hintUses])
        | exact sub_lor (sub_bitOf (by simp [atomNames, atomUses, hintUses]))
            (sub_bitOf (by simp [atomNames, atomUses, hintUses]))
        | exact sub_lor (sub_bitOf (by simp [atomNames, atomUses, hintUses]))
            (destB_sub fun x hx ↦ by simp [atomNames, atomUses, hintUses, hx])
  | keccak ins outs _ _ =>
    exact sub_lor (sub_bitsOf fun x hx ↦ by simp [atomNames, atomUses, hx])
      (sub_bitsOf fun x hx ↦ by simp [atomNames, atomUses, hx])
  | _ =>
    first
      | exact sub_bitOf (by simp [atomNames, atomUses])
      | exact sub_lor (sub_bitOf (by simp [atomNames, atomUses])) (sub_bitOf (by simp [atomNames, atomUses]))
      | exact sub_lor (sub_bitOf (by simp [atomNames, atomUses]))
          (sub_lor (sub_bitOf (by simp [atomNames, atomUses])) (sub_bitOf (by simp [atomNames, atomUses])))

/-! ## The checks -/

/-- A constant known nonzero: a limb not zero. -/
def cnz (c : E) : Bool := !(c.limb 0 == 0) || !(c.limb 1 == 0)

/-- **The values known nonzero once an atom's equation holds**: a constant's value whose limbs are not both zero,
the factors of a product known nonzero, the product of factors known nonzero. -/
def nzStep (K : ℕ) (a : Atom) : ℕ := Atom.casesOn (motive := fun _ ↦ ℕ) a
  (fun d c ↦ Bool.rec (motive := fun _ ↦ ℕ) K (Nat.lor K (bitOf d)) (cnz c)) (fun _ _ _ ↦ K)
  (fun d x y ↦ Bool.rec (motive := fun _ ↦ ℕ)
    (Bool.rec (motive := fun _ ↦ ℕ) K (Nat.lor K (bitOf d)) (memB K x && memB K y))
    (Nat.lor (Nat.lor K (bitOf x)) (bitOf y)) (memB K d))
  (fun _ _ ↦ K) (fun _ _ _ ↦ K) (fun _ _ ↦ K) (fun _ _ _ ↦ K) (fun _ _ _ _ _ ↦ K) (fun _ _ ↦ K)
  (fun _ _ _ _ ↦ K) (fun _ _ ↦ K) (fun _ ↦ K) (fun _ _ ↦ K)

/-- **A load not designated a read stores a named value** (`isRead`). -/
def storeChk (isRead : V → V → ℕ → Bool) (N _K : ℕ) (a : Atom) : Bool := Atom.casesOn (motive := fun _ ↦ Bool) a
  (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true)
  (fun d p off ↦ isRead d p off || memB N d)
  (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ _ ↦ true)
  (fun _ _ ↦ true) (fun _ ↦ true) (fun _ _ ↦ true)

/-- **A `mul` with a factor not named has its other factor or its product known nonzero.** -/
def mulChk (N K : ℕ) (a : Atom) : Bool := Atom.casesOn (motive := fun _ ↦ Bool) a
  (fun _ _ ↦ true) (fun _ _ _ ↦ true)
  (fun d x y ↦ (memB N x || memB K y || memB K d) && (memB N y || memB K x || memB K d))
  (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true) (fun _ _ ↦ true)
  (fun _ _ _ _ ↦ true) (fun _ _ ↦ true) (fun _ ↦ true) (fun _ _ ↦ true)

/-! ## The pass -/

/-- A pass's result: whether its checks pass, the values named and known nonzero after it. -/
abbrev NR := Bool × ℕ × ℕ

/-- The rest `k` of a block after a statement's result `r`, if its checks pass. -/
def stepL (r : NR) (k : ℕ → ℕ → NR) : NR :=
  Bool.rec (motive := fun _ ↦ NR) (false, r.2.1, r.2.2) (k r.2.1 r.2.2) r.1

/-- A branch's result from its arms': both arms' checks, the values both name, the nonzero values `K` from before. -/
def iteR (K : ℕ) (rz rn : NR) : NR := (rz.1 && rn.1, Nat.land rz.2.1 rn.2.1, K)

/-- Arms' results: every arm's checks, the values every arm names (`none` for no arm). -/
def armR (r : NR) (rs : Bool × Option ℕ) : Bool × Option ℕ :=
  (r.1 && rs.1, some (Option.casesOn (motive := fun _ ↦ ℕ) rs.2 r.2.1 (Nat.land r.2.1)))

/-- A `match`'s result from its arms'. -/
def matchR (N K : ℕ) (ra : Bool × Option ℕ) : NR := (ra.1, Option.casesOn (motive := fun _ ↦ ℕ) ra.2 N id, K)

/-- **A statement's pass** from the values named `N` and nonzero `K`, each atom checked by `chk`. -/
noncomputable def walkS (chk : ℕ → ℕ → Atom → Bool) (s : Stmt) : ℕ → ℕ → NR :=
  Stmt.rec (motive_1 := fun _ ↦ ℕ → ℕ → NR) (motive_2 := fun _ ↦ ℕ → ℕ → NR)
    (motive_3 := fun _ ↦ ℕ → ℕ → Bool × Option ℕ)
    (fun a N K ↦ (chk N K a, Nat.lor N (namesB a), nzStep K a))
    (fun c _ _ hz hn N K ↦ iteR K (hz (Nat.lor N (bitOf c)) K) (hn (Nat.lor N (bitOf c)) K))
    (fun _ _ ha N K ↦ matchR N K (ha N K)) (fun _ args rets N K ↦ (true, Nat.lor N (bitsOf (args ++ rets)), K))
    (fun c _ args N K ↦ (true, Nat.lor N (bitsOf (c :: args)), K))
    (fun _ _ args rets N K ↦ (true, Nat.lor N (bitsOf (args ++ rets)), K)) (fun _ N K ↦ (true, N, K))
    (fun N K ↦ (true, N, K)) (fun _ _ hs hss N K ↦ stepL (hs N K) hss)
    (fun _ _ ↦ (true, none)) (fun _ _ ha has N K ↦ armR (ha N K) (has N K)) s

/-- **A block's pass.** -/
noncomputable def walkL (chk : ℕ → ℕ → Atom → Bool) (ss : List Stmt) : ℕ → ℕ → NR :=
  Stmt.rec_1 (motive_1 := fun _ ↦ ℕ → ℕ → NR) (motive_2 := fun _ ↦ ℕ → ℕ → NR)
    (motive_3 := fun _ ↦ ℕ → ℕ → Bool × Option ℕ)
    (fun a N K ↦ (chk N K a, Nat.lor N (namesB a), nzStep K a))
    (fun c _ _ hz hn N K ↦ iteR K (hz (Nat.lor N (bitOf c)) K) (hn (Nat.lor N (bitOf c)) K))
    (fun _ _ ha N K ↦ matchR N K (ha N K)) (fun _ args rets N K ↦ (true, Nat.lor N (bitsOf (args ++ rets)), K))
    (fun c _ args N K ↦ (true, Nat.lor N (bitsOf (c :: args)), K))
    (fun _ _ args rets N K ↦ (true, Nat.lor N (bitsOf (args ++ rets)), K)) (fun _ N K ↦ (true, N, K))
    (fun N K ↦ (true, N, K)) (fun _ _ hs hss N K ↦ stepL (hs N K) hss)
    (fun _ _ ↦ (true, none)) (fun _ _ ha has N K ↦ armR (ha N K) (has N K)) ss

/-- **Arms' passes.** -/
noncomputable def walkA (chk : ℕ → ℕ → Atom → Bool) (as : List (List Stmt)) : ℕ → ℕ → Bool × Option ℕ :=
  Stmt.rec_2 (motive_1 := fun _ ↦ ℕ → ℕ → NR) (motive_2 := fun _ ↦ ℕ → ℕ → NR)
    (motive_3 := fun _ ↦ ℕ → ℕ → Bool × Option ℕ)
    (fun a N K ↦ (chk N K a, Nat.lor N (namesB a), nzStep K a))
    (fun c _ _ hz hn N K ↦ iteR K (hz (Nat.lor N (bitOf c)) K) (hn (Nat.lor N (bitOf c)) K))
    (fun _ _ ha N K ↦ matchR N K (ha N K)) (fun _ args rets N K ↦ (true, Nat.lor N (bitsOf (args ++ rets)), K))
    (fun c _ args N K ↦ (true, Nat.lor N (bitsOf (c :: args)), K))
    (fun _ _ args rets N K ↦ (true, Nat.lor N (bitsOf (args ++ rets)), K)) (fun _ N K ↦ (true, N, K))
    (fun N K ↦ (true, N, K)) (fun _ _ hs hss N K ↦ stepL (hs N K) hss)
    (fun _ _ ↦ (true, none)) (fun _ _ ha has N K ↦ armR (ha N K) (has N K)) as

section Eqs

variable (chk : ℕ → ℕ → Atom → Bool) (N K : ℕ)

theorem walkS_atom (a : Atom) : walkS chk (.atom a) N K = (chk N K a, Nat.lor N (namesB a), nzStep K a) := rfl
theorem walkS_ite (c : V) (z n : List Stmt) : walkS chk (.ite c z n) N K =
    iteR K (walkL chk z (Nat.lor N (bitOf c)) K) (walkL chk n (Nat.lor N (bitOf c)) K) := rfl
theorem walkS_match (x : V) (arms : List (List Stmt)) :
    walkS chk (.match_ x arms) N K = matchR N K (walkA chk arms N K) := rfl
theorem walkS_call (f : FnId) (args rets : List V) :
    walkS chk (.call f args rets) N K = (true, Nat.lor N (bitsOf (args ++ rets)), K) := rfl
theorem walkS_callIf (c : V) (f : FnId) (args : List V) :
    walkS chk (.callIf c f args) N K = (true, Nat.lor N (bitsOf (c :: args)), K) := rfl
theorem walkS_dispatch (x : V) (fs : List FnId) (args rets : List V) :
    walkS chk (.dispatch x fs args rets) N K = (true, Nat.lor N (bitsOf (args ++ rets)), K) := rfl
theorem walkS_ret (vs : List V) : walkS chk (.ret vs) N K = (true, N, K) := rfl
theorem walkL_nil : walkL chk [] N K = (true, N, K) := rfl
theorem walkL_cons (s : Stmt) (ss : List Stmt) :
    walkL chk (s :: ss) N K = stepL (walkS chk s N K) (walkL chk ss) := rfl
theorem walkA_nil : walkA chk [] N K = (true, none) := rfl
theorem walkA_cons (a : List Stmt) (as : List (List Stmt)) :
    walkA chk (a :: as) N K = armR (walkL chk a N K) (walkA chk as N K) := rfl

end Eqs

/-! ## Runs -/

/-- The values `V.n i` of the index ranges `[lo, hi)`. -/
def vsOf (rs : List (ℕ × ℕ)) : List V := rs.flatMap fun r ↦ (List.range' r.1 (r.2 - r.1)).map V.n

/-- `A ⊆ B`, as sets. -/
def subB (A B : ℕ) : Bool := Nat.beq (Nat.land A B) A

theorem memB_of_subB {A B : ℕ} (h : subB A B = true) {v : V} (hv : memB A v = true) : memB B v = true := by
  have e : Nat.land A B = A := Nat.eq_of_beq_eq_true h
  have := memB_land A B v
  rw [e, hv] at this
  simpa using this.symm

/-- **A run's pass from stated values**: from the values named `N` and nonzero `K`, the run `ss` passes, and after
it the values named include `N'` and the nonzero ones `K'`. -/
noncomputable def runB (chk : ℕ → ℕ → Atom → Bool) (N K : List V) (ss : List Stmt) (N' K' : List V) : Bool :=
  (walkL chk ss (bitsOf N) (bitsOf K)).1 && subB (bitsOf N') (walkL chk ss (bitsOf N) (bitsOf K)).2.1 &&
    subB (bitsOf K') (walkL chk ss (bitsOf N) (bitsOf K)).2.2

/-- **The pass by runs**: the statements of `ss` from `o` in runs of the listed lengths, each from the values the
previous run states (`N`, `K` the first's), the last run the rest. -/
noncomputable def chainB (chk : ℕ → ℕ → Atom → Bool) (ss : List Stmt) (N K : List V) (o : ℕ) :
    List (ℕ × List V × List V) → Bool
  | [] => runB chk N K (ss.drop o) [] []
  | (n, N', K') :: rest => runB chk N K ((ss.drop o).take n) N' K' && chainB chk ss N' K' (o + n) rest

/-- **The pass over `fn`** from its parameters named and the values `nz` nonzero, by the runs `runs` (none: one
pass). -/
noncomputable def namedC (chk : ℕ → ℕ → Atom → Bool) (nz : List V) (fn : Fn) (runs : List (ℕ × List V × List V)) : Bool :=
  chainB chk fn.body fn.params nz 0 runs

theorem chainB_nil {chk : ℕ → ℕ → Atom → Bool} {ss : List Stmt} {N K : List V} {o : ℕ}
    (h : runB chk N K (ss.drop o) [] [] = true) : chainB chk ss N K o [] = true := h

theorem chainB_cons {chk : ℕ → ℕ → Atom → Bool} {ss : List Stmt} {N K : List V} {o n : ℕ} {N' K' : List V}
    {rest : List (ℕ × List V × List V)} (h1 : runB chk N K ((ss.drop o).take n) N' K' = true)
    (h2 : chainB chk ss N' K' (o + n) rest = true) : chainB chk ss N K o ((n, N', K') :: rest) = true := by
  simp only [chainB, h1, h2, Bool.and_self]

/-! ## Soundness -/

/-- The events of an outcome that does not get stuck. -/
def outEvs : Out → Option (List Ev)
  | .fall es => some es
  | .ret es _ => some es
  | .stuck => none

theorem outEvs_pre (es0 : List Ev) : ∀ o : Out, outEvs (o.pre es0) = (outEvs o).map (es0 ++ ·)
  | .fall _ => rfl
  | .ret _ _ => rfl
  | .stuck => rfl

section Sound

variable {chk : ℕ → ℕ → Atom → Bool} {rd : Reader} {σ : Val} {params : List V}

/-- Every value of `N` is named by the parameters or the events `pre`. -/
def NInv (N : ℕ) (params : List V) (pre : List Ev) : Prop := ∀ v, memB N v = true → NamedBy params pre v

/-- Every value of `K` is nonzero. -/
def KInv (σ : Val) (K : ℕ) : Prop := ∀ v, memB K v = true → σ v ≠ 0

theorem NInv.append {N : ℕ} {pre : List Ev} (h : NInv N params pre) (more : List Ev) :
    NInv N params (pre ++ more) := fun v hv ↦
  (h v hv).imp_right fun ⟨e, he, hn⟩ ↦ ⟨e, List.mem_append_left _ he, hn⟩

theorem NInv.lor {N S : ℕ} {pre es : List Ev} {l : List V} (h : NInv N params pre) (hS : Sub S l)
    (hl : ∀ v ∈ l, ∃ e ∈ es, v ∈ e.names) : NInv (Nat.lor N S) params (pre ++ es) := fun v hv ↦ by
  rw [memB_lor, Bool.or_eq_true] at hv
  rcases hv with hv | hv
  · exact (h v hv).imp_right fun ⟨e, he, hn⟩ ↦ ⟨e, List.mem_append_left _ he, hn⟩
  · obtain ⟨e, he, hn⟩ := hl v (hS v hv)
    exact Or.inr ⟨e, List.mem_append_right _ he, hn⟩

theorem NInv.land {A B : ℕ} {pre : List Ev} (h : NInv A params pre) : NInv (Nat.land A B) params pre := fun v hv ↦ by
  rw [memB_land, Bool.and_eq_true] at hv
  exact h v hv.1

theorem KInv.lor {K S : ℕ} (h : KInv σ K) {l : List V} (hS : Sub S l) (hl : ∀ v ∈ l, σ v ≠ 0) :
    KInv σ (Nat.lor K S) := fun v hv ↦ by
  rw [memB_lor, Bool.or_eq_true] at hv
  exact hv.elim (h v) fun hv ↦ hl v (hS v hv)

theorem cnz_ne {c : E} (h : cnz c = true) : c ≠ 0 := by
  rintro rfl
  simp [cnz, limb_zero] at h

theorem kInv_nzStep {K : ℕ} (hK : KInv σ K) {a : Atom} (ha : a.Holds rd σ) : KInv σ (nzStep K a) := by
  cases a with
  | const d c =>
    show KInv σ (Bool.rec K (Nat.lor K (bitOf d)) (cnz c))
    cases hc : cnz c
    · exact hK
    · exact hK.lor (sub_bitOf (List.mem_singleton_self _)) fun v hv ↦ by
        simp only [List.mem_singleton] at hv; subst hv
        simp only [Atom.Holds] at ha; rw [ha]; exact cnz_ne hc
  | mul d x y =>
    show KInv σ (Bool.rec (Bool.rec K (Nat.lor K (bitOf d)) (memB K x && memB K y))
      (Nat.lor (Nat.lor K (bitOf x)) (bitOf y)) (memB K d))
    simp only [Atom.Holds] at ha
    cases hd : memB K d
    · cases hxy : (memB K x && memB K y)
      · exact hK
      · simp only [Bool.and_eq_true] at hxy
        exact hK.lor (sub_bitOf (List.mem_singleton_self _)) fun v hv ↦ by
          simp only [List.mem_singleton] at hv; subst hv
          rw [ha]; exact mul_ne_zero (hK x hxy.1) (hK y hxy.2)
    · have h0 : σ x * σ y ≠ 0 := by rw [← ha]; exact hK d hd
      exact (hK.lor (sub_bitOf (List.mem_singleton_self _)) fun v hv ↦ by
        simp only [List.mem_singleton] at hv; subst hv; exact left_ne_zero_of_mul h0).lor
        (sub_bitOf (List.mem_singleton_self _)) fun v hv ↦ by
          simp only [List.mem_singleton] at hv; subst hv; exact right_ne_zero_of_mul h0
  | _ => exact hK

/-- **Every atom of `es` after `pre` passes `chk`** at sets of values named before it and nonzero. -/
def Good (chk : ℕ → ℕ → Atom → Bool) (params : List V) (σ : Val) (pre es : List Ev) : Prop :=
  ∀ pre1 a rest, es = pre1 ++ .atom a :: rest → ∃ N K, NInv N params (pre ++ pre1) ∧ KInv σ K ∧ chk N K a = true

theorem good_nil (pre : List Ev) : Good chk params σ pre [] := fun pre1 _ _ h ↦ by
  cases pre1 <;> cases h

theorem good_single {pre : List Ev} {e : Ev}
    (h : ∀ a, e = .atom a → ∃ N K, NInv N params pre ∧ KInv σ K ∧ chk N K a = true) :
    Good chk params σ pre [e] := fun pre1 a rest he ↦ by
  rcases pre1 with _ | ⟨x, pre1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    simpa using h a he.1
  · simp only [List.cons_append, List.cons.injEq] at he
    cases pre1 <;> cases he.2

theorem good_none {pre es : List Ev} (h : ∀ e ∈ es, ∀ a, e ≠ .atom a) : Good chk params σ pre es :=
  fun pre1 a rest he ↦ absurd rfl (h _ (by rw [he]; simp) a)

theorem good_append {pre es1 es2 : List Ev} (h1 : Good chk params σ pre es1)
    (h2 : Good chk params σ (pre ++ es1) es2) : Good chk params σ pre (es1 ++ es2) := by
  intro pre1 a rest h
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2'⟩ | ⟨c', rfl, h1'⟩
  · simpa [List.append_assoc] using h2 a' a rest h2'
  · rcases c' with _ | ⟨x, c''⟩
    · simp only [List.nil_append] at h1'
      simpa using h2 [] a rest h1'.symm
    · simp only [List.cons_append, List.cons.injEq] at h1'
      obtain ⟨rfl, -⟩ := h1'
      exact h1 pre1 a c'' rfl

theorem stepL_true {r : NR} {k : ℕ → ℕ → NR} (h : r.1 = true) : stepL r k = k r.2.1 r.2.2 := by
  simp [stepL, h]

theorem stepL_fst {r : NR} {k : ℕ → ℕ → NR} (h : (stepL r k).1 = true) : r.1 = true ∧ (k r.2.1 r.2.2).1 = true := by
  cases hr : r.1
  · simp [stepL, hr] at h
  · exact ⟨rfl, by rwa [stepL_true hr] at h⟩

/-- **The arm a `match` takes passes**, and the values every arm names are named by it. -/
theorem walkA_get {N K : ℕ} : ∀ {arms : List (List Stmt)} {j : ℕ} {arm : List Stmt}, arms[j]? = some arm →
    (walkA chk arms N K).1 = true → (walkL chk arm N K).1 = true ∧
      ∀ v, memB (matchR N K (walkA chk arms N K)).2.1 v = true → memB (walkL chk arm N K).2.1 v = true
  | [], _, _, h, _ => by simp at h
  | a :: as, 0, arm, h, hb => by
    obtain rfl := Option.some.inj h
    rw [walkA_cons] at hb ⊢
    simp only [armR, Bool.and_eq_true] at hb
    refine ⟨hb.1, fun v hv ↦ ?_⟩
    simp only [matchR, armR, id] at hv
    cases ho : (walkA chk as N K).2 with
    | none => rw [ho] at hv; exact hv
    | some M => rw [ho] at hv; simp only [memB_land, Bool.and_eq_true] at hv; exact hv.1
  | a :: as, j + 1, arm, h, hb => by
    rw [walkA_cons] at hb ⊢
    simp only [armR, Bool.and_eq_true] at hb
    have hj : as[j]? = some arm := by simpa using h
    obtain ⟨h1, h2⟩ := walkA_get hj hb.2
    refine ⟨h1, fun v hv ↦ h2 v ?_⟩
    simp only [matchR, armR, id] at hv ⊢
    cases ho : (walkA chk as N K).2 with
    | none =>
      cases as with
      | nil => simp at hj
      | cons b bs => simp [walkA_cons, armR] at ho
    | some M => rw [ho] at hv; simp only [memB_land, Bool.and_eq_true] at hv; exact hv.2

theorem pick_evs {x : V} {args rets : List V} {es : List Ev} :
    ∀ (fs : List FnId) (j : ℕ), outEvs (pick σ x args rets j fs) = some es →
      ∃ f, pick σ x args rets j fs = .fall [.call f args rets]
  | [], _, h => by simp [pick, outEvs] at h
  | f :: fs, j, h => by
    unfold pick at h ⊢
    split_ifs at h ⊢ with hx
    · exact ⟨f, rfl⟩
    · exact pick_evs fs (j + 1) h

/-- A call event names its arguments and returns. -/
theorem names_call {f : FnId} {args rets : List V} :
    ∀ v ∈ args ++ rets, ∃ e ∈ [Ev.call f args rets], v ∈ e.names :=
  fun v hv ↦ ⟨_, List.mem_singleton_self _, by simpa [Ev.names, Ev.uses] using hv⟩

mutual
theorem walk1_nm : ∀ (s : Stmt) {N K : ℕ} {pre es : List Ev}, (walkS chk s N K).1 = true →
    NInv N params pre → KInv σ K → outEvs (walk1 σ s) = some es → (∀ e ∈ es, e.Holds rd σ) →
    Good chk params σ pre es ∧ ∀ es', walk1 σ s = .fall es' →
      KInv σ (walkS chk s N K).2.2 ∧ NInv (walkS chk s N K).2.1 params (pre ++ es')
  | .atom a, N, K, pre, es, hs, hN, hK, he, hh => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    have ha : a.Holds rd σ := hh _ (List.mem_singleton_self _)
    refine ⟨good_single fun a' h ↦ ?_, fun es' h ↦ ?_⟩
    · cases h
      exact ⟨N, K, by simpa using hN, hK, hs⟩
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      exact ⟨kInv_nzStep hK ha, hN.lor (namesB_sub a) fun v hv ↦ ⟨.atom a, List.mem_singleton_self _, hv⟩⟩
  | .ite c z n, N, K, pre, es, hs, hN, hK, he, hh => by
    have hNc : NInv (Nat.lor N (bitOf c)) params (pre ++ [.inK c]) :=
      hN.lor (sub_bitOf (List.mem_singleton_self c)) fun v hv ↦
        ⟨.inK c, List.mem_singleton_self _, by simp only [List.mem_singleton] at hv; simp [hv, Ev.names, Ev.uses]⟩
    rw [walkS_ite] at hs ⊢
    simp only [iteR, Bool.and_eq_true] at hs ⊢
    rw [walk1, outEvs_pre] at he
    obtain ⟨es1, h1, rfl⟩ := Option.map_eq_some_iff.mp he
    have hh1 : ∀ e ∈ es1, e.Holds rd σ := fun e he' ↦ hh e (List.mem_append_right _ he')
    have hb : Good chk params σ (pre ++ [.inK c]) es1 ∧ ∀ es', (if σ c = 0 then walk σ z else walk σ n) = .fall es' →
        NInv (Nat.land (walkL chk z (Nat.lor N (bitOf c)) K).2.1 (walkL chk n (Nat.lor N (bitOf c)) K).2.1)
          params (pre ++ [.inK c] ++ es') := by
      by_cases h0 : σ c = 0
      · rw [ite_eq_left h0] at h1 ⊢
        obtain ⟨hg, hf⟩ := walk_nm z hs.1 hNc hK h1 hh1
        exact ⟨hg, fun es' hw ↦ (hf es' hw).2.land⟩
      · rw [ite_eq_right h0] at h1 ⊢
        obtain ⟨hg, hf⟩ := walk_nm n hs.2 hNc hK h1 hh1
        refine ⟨hg, fun es' hw v hv ↦ (hf es' hw).2 v ?_⟩
        rw [memB_land, Bool.and_eq_true] at hv
        exact hv.2
    refine ⟨good_append (good_single fun _ h ↦ by cases h) hb.1, fun es' h ↦ ⟨hK, ?_⟩⟩
    rw [walk1] at h
    cases hw : (if σ c = 0 then walk σ z else walk σ n) with
    | fall es2 =>
      rw [hw] at h
      simp only [Out.pre, Out.fall.injEq] at h
      subst h
      simpa [List.append_assoc] using hb.2 es2 hw
    | ret _ _ => rw [hw] at h; simp [Out.pre] at h
    | stuck => rw [hw] at h; simp [Out.pre] at h
  | .match_ x arms, N, K, pre, es, hs, hN, hK, he, hh => by
    rw [walkS_match] at hs ⊢
    rw [walk1] at he
    obtain ⟨k, arm, hk, hwa, hg, hf⟩ := walkArms_nm x arms 0 hs hN hK he hh
    obtain ⟨-, hsub⟩ := walkA_get (N := N) (K := K) hk hs
    refine ⟨hg, fun es' h ↦ ⟨hK, fun v hv ↦ ?_⟩⟩
    rw [walk1, hwa] at h
    exact hf es' h v (hsub v hv)
  | .call f args rets, N, K, pre, es, _, hN, hK, he, _ => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨good_single (fun _ h ↦ by cases h), fun es' h ↦ ⟨hK, ?_⟩⟩
    simp only [walk1, Out.fall.injEq] at h
    subst h
    exact hN.lor (sub_bitsOf fun _ h ↦ h) names_call
  | .callIf c f args, N, K, pre, es, _, hN, hK, he, _ => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨good_none fun e he a ↦ ?_, fun es' h ↦ ⟨hK, ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact fun h ↦ by cases h
      · split_ifs <;> exact fun h ↦ by cases h
    · simp only [walk1, Out.fall.injEq] at h
      subst h
      refine hN.lor (sub_bitsOf fun _ h ↦ h) fun v hv ↦ ?_
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨.inK v, List.mem_cons_self, by simp [Ev.names, Ev.uses]⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by split_ifs <;> simp [Ev.names, Ev.uses, hv]⟩
  | .dispatch x fs args rets, N, K, pre, es, _, hN, hK, he, _ => by
    rw [walk1] at he
    obtain ⟨f, hf⟩ := pick_evs fs 0 he
    rw [hf] at he
    simp only [outEvs, Option.some.injEq] at he
    subst he
    refine ⟨good_single (fun _ h ↦ by cases h), fun es' h ↦ ⟨hK, ?_⟩⟩
    rw [walk1, hf, Out.fall.injEq] at h
    subst h
    exact hN.lor (sub_bitsOf fun _ h ↦ h) names_call
  | .ret vs, N, K, pre, es, _, _, _, he, _ => by
    simp only [walk1, outEvs, Option.some.injEq] at he
    subst he
    exact ⟨good_nil pre, fun es' h ↦ by simp [walk1] at h⟩

theorem walk_nm : ∀ (ss : List Stmt) {N K : ℕ} {pre es : List Ev}, (walkL chk ss N K).1 = true →
    NInv N params pre → KInv σ K → outEvs (walk σ ss) = some es → (∀ e ∈ es, e.Holds rd σ) →
    Good chk params σ pre es ∧ ∀ es', walk σ ss = .fall es' →
      KInv σ (walkL chk ss N K).2.2 ∧ NInv (walkL chk ss N K).2.1 params (pre ++ es')
  | [], N, K, pre, es, _, hN, hK, he, _ => by
    simp only [walk, outEvs, Option.some.injEq] at he
    subst he
    refine ⟨good_nil pre, fun es' h ↦ ?_⟩
    simp only [walk, Out.fall.injEq] at h
    subst h
    rw [List.append_nil]
    exact ⟨hK, hN⟩
  | s :: ss, N, K, pre, es, hs, hN, hK, he, hh => by
    rw [walkL_cons] at hs ⊢
    obtain ⟨hs1, hs2⟩ := stepL_fst hs
    rw [stepL_true hs1]
    rw [walk] at he
    cases h1 : walk1 σ s with
    | fall es1 =>
      rw [h1, Out.seq, outEvs_pre] at he
      obtain ⟨es2, h2, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hg1, hf1⟩ := walk1_nm s hs1 hN hK (by rw [h1]; rfl) fun e he' ↦ hh e (List.mem_append_left _ he')
      obtain ⟨hK1, hN1⟩ := hf1 es1 h1
      obtain ⟨hg2, hf2⟩ := walk_nm ss hs2 hN1 hK1 h2 fun e he' ↦ hh e (List.mem_append_right _ he')
      refine ⟨good_append hg1 hg2, fun es' h ↦ ?_⟩
      rw [walk, h1, Out.seq] at h
      cases h3 : walk σ ss with
      | fall es3 =>
        rw [h3] at h
        simp only [Out.pre, Out.fall.injEq] at h
        subst h
        obtain ⟨hK2, hN2⟩ := hf2 es3 h3
        exact ⟨hK2, by rw [← List.append_assoc]; exact hN2⟩
      | ret _ _ => rw [h3] at h; simp [Out.pre] at h
      | stuck => rw [h3] at h; simp [Out.pre] at h
    | ret es1 vs =>
      rw [h1, Out.seq] at he
      refine ⟨(walk1_nm s hs1 hN hK (by rw [h1]; exact he) hh).1, fun es' h ↦ ?_⟩
      rw [walk, h1, Out.seq] at h
      cases h
    | stuck =>
      rw [h1, Out.seq] at he
      simp [outEvs] at he

theorem walkArms_nm (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {N K : ℕ} {pre es : List Ev},
    (walkA chk arms N K).1 = true → NInv N params pre → KInv σ K → outEvs (walkArms σ x j arms) = some es →
    (∀ e ∈ es, e.Holds rd σ) → ∃ (k : ℕ) (arm : List Stmt), arms[k]? = some arm ∧ walkArms σ x j arms = walk σ arm ∧
      Good chk params σ pre es ∧ ∀ es', walk σ arm = .fall es' → NInv (walkL chk arm N K).2.1 params (pre ++ es')
  | [], _, N, K, pre, es, _, _, _, he, _ => by simp [walkArms, outEvs] at he
  | a :: as, j, N, K, pre, es, hs, hN, hK, he, hh => by
    rw [walkA_cons] at hs
    simp only [armR, Bool.and_eq_true] at hs
    by_cases hx : σ x = ofK (addressOfIndex j)
    · have hw : walkArms σ x j (a :: as) = walk σ a := by rw [walkArms, ite_eq_left hx]
      rw [hw] at he
      obtain ⟨hg, hf⟩ := walk_nm a hs.1 hN hK he hh
      exact ⟨0, a, rfl, hw, hg, fun es' h ↦ (hf es' h).2⟩
    · have hw : walkArms σ x j (a :: as) = walkArms σ x (j + 1) as := by rw [walkArms, ite_eq_right hx]
      rw [hw] at he
      obtain ⟨k, arm, hk, hwa, hg, hf⟩ := walkArms_nm x as (j + 1) hs.2 hN hK he hh
      exact ⟨k + 1, arm, by simpa using hk, hw.trans hwa, hg, hf⟩
end

/-- **A run's pass is sound**, and after a run that falls through, the stated values named and nonzero. -/
theorem run_sound {N K N' K' : List V} {ss : List Stmt} {pre es : List Ev} (h : runB chk N K ss N' K' = true)
    (hN : NInv (bitsOf N) params pre) (hK : KInv σ (bitsOf K)) (he : outEvs (walk σ ss) = some es)
    (hh : ∀ e ∈ es, e.Holds rd σ) :
    Good chk params σ pre es ∧ ∀ es', walk σ ss = .fall es' →
      KInv σ (bitsOf K') ∧ NInv (bitsOf N') params (pre ++ es') := by
  simp only [runB, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hN'⟩, hK'⟩ := h
  obtain ⟨hg, hf⟩ := walk_nm ss hb hN hK he hh
  refine ⟨hg, fun es' hw ↦ ?_⟩
  obtain ⟨hK1, hN1⟩ := hf es' hw
  exact ⟨fun v hv ↦ hK1 v (memB_of_subB hK' hv), fun v hv ↦ hN1 v (memB_of_subB hN' hv)⟩

/-- **The pass by runs is sound**: each run's (`run_sound`), the next from the values the previous one states. -/
theorem chain_sound {ss : List Stmt} : ∀ (rest : List (ℕ × List V × List V)) {N K : List V} {o : ℕ}
    {pre es : List Ev}, chainB chk ss N K o rest = true → NInv (bitsOf N) params pre → KInv σ (bitsOf K) →
      outEvs (walk σ (ss.drop o)) = some es → (∀ e ∈ es, e.Holds rd σ) → Good chk params σ pre es
  | [], _, _, _, _, _, h, hN, hK, he, hh => (run_sound h hN hK he hh).1
  | (n, N', K') :: rest, N, K, o, pre, es, h, hN, hK, he, hh => by
    simp only [chainB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hsplit : ss.drop o = (ss.drop o).take n ++ ss.drop (o + n) := by
      rw [← List.drop_drop]
      exact (List.take_append_drop n _).symm
    rw [hsplit, walk_append] at he
    cases hA : walk σ ((ss.drop o).take n) with
    | fall es1 =>
      rw [hA] at he
      simp only [Out.seq] at he
      rw [outEvs_pre] at he
      obtain ⟨es2, h2e, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hg1, hf1⟩ := run_sound h1 hN hK (by rw [hA]; rfl) fun e he' ↦ hh e (List.mem_append_left _ he')
      obtain ⟨hK1, hN1⟩ := hf1 es1 hA
      exact good_append hg1 (chain_sound rest h2 hN1 hK1 h2e fun e he' ↦ hh e (List.mem_append_right _ he'))
    | ret es1 vs =>
      rw [hA] at he
      simp only [Out.seq] at he
      exact (run_sound h1 hN hK (by rw [hA]; exact he) hh).1
    | stuck =>
      rw [hA] at he
      simp [Out.seq, outEvs] at he

/-- **The pass is sound**: on a path the body returns along whose events hold, the values `nz` nonzero, every atom
passes `chk` at sets of values named before it and nonzero. -/
theorem namedC_sound {nz : List V} {fn : Fn} {runs : List (ℕ × List V × List V)} (h : namedC chk nz fn runs = true)
    (hnz : ∀ v ∈ nz, σ v ≠ 0) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) : Good chk fn.params σ [] es :=
  chain_sound runs h (fun v hv ↦ Or.inl (memB_bitsOf hv)) (fun v hv ↦ hnz v (memB_bitsOf hv))
    (by rw [List.drop_zero, hw]; rfl) hh

/-- **Stores of named values**: every load of the path not designated a read has its value named before it. -/
theorem stores_sound {isRead : V → V → ℕ → Bool} {nz : List V} {fn : Fn} {runs : List (ℕ × List V × List V)}
    (h : namedC (storeChk isRead) nz fn runs = true) (hnz : ∀ v ∈ nz, σ v ≠ 0) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) :
    ∀ pre d p off rest, es = pre ++ .atom (.load d p off) :: rest → isRead d p off = false →
      NamedBy fn.params pre d := by
  intro pre d p off rest he hr
  obtain ⟨N, K, hN, -, hc⟩ := namedC_sound h hnz hw hh pre _ rest he
  simp only [storeChk, hr, Bool.false_or] at hc
  simpa using hN d hc

/-- **Back-solved products' other factors nonzero**: on the path, every `mul` back-solving a factor not named before
it has its other factor nonzero. -/
theorem mulNz_sound {nz : List V} {fn : Fn} {runs : List (ℕ × List V × List V)}
    (h : namedC mulChk nz fn runs = true) (hnz : ∀ v ∈ nz, σ v ≠ 0) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) :
    ∀ pre d a b rest, es = pre ++ .atom (.mul d a b) :: rest →
      (¬ NamedBy fn.params pre a → σ b ≠ 0) ∧ (¬ NamedBy fn.params pre b → σ a ≠ 0) := by
  intro pre d a b rest he
  obtain ⟨N, K, hN, hK, hc⟩ := namedC_sound h hnz hw hh pre _ rest he
  have hN' : NInv N fn.params pre := by simpa using hN
  have hm : σ d = σ a * σ b := by
    have := hh (.atom (.mul d a b)) (by rw [he]; simp)
    simpa [Ev.Holds, Atom.Holds] using this
  simp only [mulChk, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨h1, h2⟩ := hc
  have hab : σ d ≠ 0 → σ a * σ b ≠ 0 := fun h0 ↦ by rw [← hm]; exact h0
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · rcases h1 with (ha | hb) | hd
    · exact absurd (hN' a ha) hn
    · exact hK b hb
    · exact right_ne_zero_of_mul (hab (hK d hd))
  · rcases h2 with (hb | ha) | hd
    · exact absurd (hN' b hb) hn
    · exact hK a ha
    · exact left_ne_zero_of_mul (hab (hK d hd))

end Sound

end

end LeanVM.Guest.Res

/-- info: 'LeanVM.Guest.Res.namedC_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Res.namedC_sound

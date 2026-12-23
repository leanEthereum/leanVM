/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.Site

  What a body's atoms say of an argument at a call site: a product of a base, a counter's power and
  constants, a word loaded from a record; and the callee a top-level dispatch enters.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.B1.Digest.Steps
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.B1.Common.Basic

/-!
# Arguments at a call site, read off the caller's atoms

The facts carried down the honest tree to the functions under `pcs_open` (`ShapeQ.lean`) pass
through arguments that are products: a level's cells are `levels · xl^PCS_LS`, a pointer times a
loop counter's power. Each is read off the caller's top-level atoms, which every returning path runs
(`atoms_hold`), by a check the kernel decides on the body:

* `prodIs atoms x base ctr e k`: the factors of `x` through the `MUL`s are `base` once, `ctr` `e`
  times and constants `g^j`, `j < 64`, whose exponents sum to `k` (`prodIs_sound`:
  `x = base · ctr^e · g^k`);
* `loadIs atoms d p off`: `d` is loaded through `p` at `off` (`loadIs_sound`);
* `scanDisp p body`: a top-level dispatch satisfying `p` before any statement that may return, whose
  entered callee is the one at its selector's exponent (`scanDisp_sound`);
* `kid_args`: at a call entered, the callee's parameter words are the argument words.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Products -/

/-- The exponent `j < 64` of the constant `g^j` the atoms set `f` to. -/
def constPow (atoms : List Atom) (f : V) : Option ℕ :=
  (List.range 64).find? fun j ↦ atoms.any (B1.Digest.isConstAt f (Nat.pow 2 j) 0)

/-- The factors tallied: how many are `base`, how many `ctr`, and the sum of the constants'
exponents; `none` when a factor is none of them. -/
def tally (atoms : List Atom) (base ctr : V) : List V → Option (ℕ × ℕ × ℕ)
  | [] => some (0, 0, 0)
  | f :: fs => (tally atoms base ctr fs).bind fun t ↦
      bif Memory.vBeq f base then some (t.1 + 1, t.2.1, t.2.2)
      else bif Memory.vBeq f ctr then some (t.1, t.2.1 + 1, t.2.2)
      else (constPow atoms f).map fun j ↦ (t.1, t.2.1, t.2.2 + j)

/-- **`x = base · ctr^e · g^k`** through the atoms' `MUL`s and constants. -/
def prodIs (atoms : List Atom) (x base ctr : V) (e k : ℕ) : Bool :=
  decide (tally atoms base ctr (B1.Digest.monoOf atoms 40 x) = some (1, e, k))

/-- **`d` is the word loaded through `p` at `off`.** -/
def loadIs (atoms : List Atom) (d p : V) (off : ℕ) : Bool := atoms.any fun
  | .load d' p' off' => Memory.vBeq d' d && Memory.vBeq p' p && Nat.beq off' off
  | _ => false

/-- **`x = base · w^e · g^k`**, `w` the word loaded through `p` at `off`. -/
def prodLoadIs (atoms : List Atom) (x base p : V) (off e k : ℕ) : Bool := atoms.any fun
  | .load m p' off' => Memory.vBeq p' p && Nat.beq off' off && prodIs atoms x base m e k
  | _ => false

/-- **`x = w · g^k`**, `w` the word loaded through `p` at `off`. -/
def loadMulIs (atoms : List Atom) (x p : V) (off k : ℕ) : Bool := atoms.any fun
  | .load m p' off' => Memory.vBeq p' p && Nat.beq off' off && prodIs atoms x m m 0 k
  | _ => false

/-- **`x` is the constant `g^j`**, `j < 64`. -/
def constIs (atoms : List Atom) (x : V) (j : ℕ) : Bool :=
  Nat.blt j 64 && atoms.any (B1.Digest.isConstAt x (Nat.pow 2 j) 0)

/-! ## A top-level dispatch -/

/-- **A top-level dispatch satisfying `p`** (selector, callees, arguments, returns), every statement
before it free of `ret`. -/
def scanDisp (p : V → List FnId → List V → List V → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => (match s with | .dispatch x fs args rets => p x fs args rets | _ => false) ||
      (Memory.Stmt.noRet s && scanDisp p ss)

end

public section

variable {rd : Reader} {σ : Val}

theorem constPow_sound {atoms : List Atom} {f : V} {j : ℕ} (h : constPow atoms f = some j)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ f = gen ^ j := by
  unfold constPow at h
  have hj : j < 64 := List.mem_range.mp (List.mem_of_find?_eq_some h)
  have hc := List.find?_some h
  rw [B1.Digest.const_sound hc hat]
  exact B1.word_two_pow hj

theorem tally_sound {atoms : List Atom} {base ctr : V} (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∀ {fs : List V} {t : ℕ × ℕ × ℕ}, tally atoms base ctr fs = some t →
      (fs.map σ).prod = σ base ^ t.1 * σ ctr ^ t.2.1 * gen ^ t.2.2
  | [], t, h => by
    obtain rfl := Option.some.inj h
    simp
  | f :: fs, t, h => by
    rw [tally] at h
    obtain ⟨t0, ht, h⟩ := Option.bind_eq_some_iff.mp h
    have ih := tally_sound hat ht
    rw [List.map_cons, List.prod_cons, ih]
    cases hb : Memory.vBeq f base with
    | true =>
      rw [hb, Bool.cond_true] at h
      obtain rfl := Option.some.inj h
      obtain rfl := Memory.vBeq_iff.mp hb
      dsimp only
      ring
    | false =>
      rw [hb, Bool.cond_false] at h
      cases hc : Memory.vBeq f ctr with
      | true =>
        rw [hc, Bool.cond_true] at h
        obtain rfl := Option.some.inj h
        obtain rfl := Memory.vBeq_iff.mp hc
        dsimp only
        ring
      | false =>
        rw [hc, Bool.cond_false] at h
        obtain ⟨j, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [constPow_sound hk hat]
        dsimp only
        ring

/-- **A product read off the atoms**: `x = base · ctr^e · g^k`. -/
theorem prodIs_sound {atoms : List Atom} {x base ctr : V} {e k : ℕ}
    (h : prodIs atoms x base ctr e k = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    σ x = σ base * σ ctr ^ e * gen ^ k := by
  rw [B1.Digest.mono_sound hat 40 x, tally_sound hat (of_decide_eq_true h), pow_one]

/-- **A word loaded through a pointer**, read off the atoms. -/
theorem loadIs_sound {atoms : List Atom} {d p : V} {off : ℕ} (h : loadIs atoms d p off = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : LoadHolds rd (σ p) off (σ d) := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a with
  | load d' p' off' =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨h1, h2⟩, ho⟩ := hp
    obtain rfl := Memory.vBeq_iff.mp h1
    obtain rfl := Memory.vBeq_iff.mp h2
    obtain rfl := Nat.eq_of_beq_eq_true ho
    exact hat _ ha
  | _ => cases hp

theorem prodLoadIs_sound {atoms : List Atom} {x base p : V} {off e k : ℕ}
    (h : prodLoadIs atoms x base p off e k = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ w, LoadHolds rd (σ p) off w ∧ σ x = σ base * w ^ e * gen ^ k := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a with
  | load m p' off' =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨h1, ho⟩, h2⟩ := hp
    obtain rfl := Memory.vBeq_iff.mp h1
    obtain rfl := Nat.eq_of_beq_eq_true ho
    exact ⟨σ m, hat _ ha, prodIs_sound h2 hat⟩
  | _ => cases hp

theorem loadMulIs_sound {atoms : List Atom} {x p : V} {off k : ℕ}
    (h : loadMulIs atoms x p off k = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ w, LoadHolds rd (σ p) off w ∧ σ x = w * gen ^ k := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  cases a with
  | load m p' off' =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨h1, ho⟩, h2⟩ := hp
    obtain rfl := Memory.vBeq_iff.mp h1
    obtain rfl := Nat.eq_of_beq_eq_true ho
    refine ⟨σ m, hat _ ha, ?_⟩
    rw [prodIs_sound h2 hat, pow_zero, mul_one]
  | _ => cases hp

theorem constIs_sound {atoms : List Atom} {x : V} {j : ℕ} (h : constIs atoms x j = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = gen ^ j := by
  unfold constIs at h
  rw [Bool.and_eq_true] at h
  rw [B1.Digest.const_sound h.2 hat]
  exact B1.word_two_pow (by simpa only [Nat.blt_eq] using h.1)

/-- **The top-level atoms of a body hold** on a returning path whose events hold. -/
theorem atoms_hold {body : List Stmt} {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) : ∀ a ∈ Res.topAtoms body, a.Holds rd σ :=
  fun _ ha ↦ hh _ (topAtoms_on_path hw ha)

/-- A dispatch that falls through entered the callee at its selector's exponent. -/
theorem pick_fall {x : V} {args rets : List V} : ∀ (gs : List FnId) (j : ℕ) {es1 : List Ev},
    pick σ x args rets j gs = .fall es1 →
      ∃ i, ∃ h : i < gs.length, σ x = ofK (addressOfIndex (j + i)) ∧ es1 = [.call gs[i] args rets]
  | [], _, _, h => by simp [pick] at h
  | g :: gs, j, es1, h => by
    unfold pick at h
    split_ifs at h with hx
    · obtain rfl := Out.fall.inj h
      exact ⟨0, Nat.succ_pos _, by rw [Nat.add_zero]; exact hx, rfl⟩
    · obtain ⟨i, hi, h1, h2⟩ := pick_fall gs (j + 1) h
      exact ⟨i + 1, Nat.succ_lt_succ hi, by rw [h1, Nat.add_assoc, Nat.add_comm 1 i], h2⟩

/-- **A returning path enters a scanned dispatch's callee**, the one at its selector's exponent. -/
theorem scanDisp_sound {p : V → List FnId → List V → List V → Bool} :
    ∀ {ss : List Stmt} {es : List Ev} {vs : List V}, scanDisp p ss = true → walk σ ss = .ret es vs →
      ∃ x fs args rets, p x fs args rets = true ∧ ∃ j, ∃ h : j < fs.length,
        σ x = ofK (addressOfIndex j) ∧ Ev.call fs[j] args rets ∈ es
  | [], _, _, h, _ => by simp [scanDisp] at h
  | s :: ss, es, vs, h, hw => by
    simp only [scanDisp, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hn, h⟩
    · cases s with
      | dispatch x fs args rets =>
        obtain ⟨es1, es2, h1, -, rfl⟩ := Res.walk_cons_noRet (s := .dispatch x fs args rets) rfl hw
        rw [walk1] at h1
        obtain ⟨i, hi, hx, rfl⟩ := pick_fall fs 0 h1
        exact ⟨x, fs, args, rets, h, i, hi, by rw [hx, Nat.zero_add],
            List.mem_append_left _ List.mem_cons_self⟩
      | _ => simp at h
    · obtain ⟨es1, es2, -, h2, rfl⟩ := Res.walk_cons_noRet hn hw
      obtain ⟨x, fs, args, rets, hp, j, hj, hx, he⟩ := scanDisp_sound h h2
      exact ⟨x, fs, args, rets, hp, j, hj, hx, List.mem_append_right _ he⟩

/-- **A callee's parameter words at a call site whose arguments the body's sites fix**: every call
of `g` in the body passes `as`. -/
theorem kid_args {fnI : Fn} {σI : Val} {es : List Ev} {vs : List V}
    (hw : walk σI fnI.body = .ret es vs) {c : Call} (hc : c ∈ calls es) {g : FnId} {as : List V}
    (hsite : Res.sitesB (fun f args _ ↦ f != g || args == as) fnI.body = true) {J : Inst}
    {bufs : List ℕ} {kids : List Tree} (hJt : J.t = .node g σ bufs kids) (hname : J.t.name = c.f)
    (hval : c.taken = true → J.t.Valid coreProgram rd (c.args.map σI) (c.rets.map σI))
    (hph : c.taken = false → ∃ g σ', J.t = .phantom g σ') :
    ∃ fn, coreProgram.find? g = some fn ∧ fn.params.map σ = as.map σI := by
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = g := by rw [← hname, hJt]; rfl
  have hs := Res.calls_sites hsite hw c hc
  simp only [hcf, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hs
  exact ⟨fn, hfn, by rw [hpar, hs]⟩

/-- A parameter's word, from the parameters' words. -/
theorem param_word {ps : List V} {l : List E} (h : ps.map σ = l) {k : ℕ} {v : V}
    (hv : ps[k]? = some v) :
    l[k]? = some (σ v) := by
  rw [← h, List.getElem?_map, hv]
  rfl

end

end LeanVM.Guest.EndExec

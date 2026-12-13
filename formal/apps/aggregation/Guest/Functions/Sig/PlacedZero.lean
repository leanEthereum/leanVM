/-
  Guest.Functions.Sig.PlacedZero

  A placed `KECCAK`'s fresh output cells hold a canonical value slot on every valid path: a
  kernel-checked dataflow over a function's body finds a check on the path that pins the slot's
  second cell.
-/

module

public import Guest.Memory.Eval
public import Guest.Memory.Alloc
public import Guest.Value.KeccakLayout
import Mathlib.Tactic.SplitIfs

/-!
# Placed writes into fresh slots

A placed `KECCAK` (`place = some c`) checks only the output's `18` bytes at byte `2c` of its two
cells (`placedBytes`). Into a cell the executor has not written it merges its value into zeros, so
the honest memory's word there must be zero outside those bytes. That is no property of the atom:
on a valid path the word is pinned by another check, a later `val` row reading the slot
(`keccakInput`'s `SlotTail` on its second cell), a copy from a sum of words within the slot's two
bytes (a digest's or an encoding's second cell), a callee reading it as a `val` argument, or the
caller reading a returned slot.

`SlotTail` facts on a path's valuation are one set of value indices (`Pins`, a bit mask, `has`).
`an1`, `anL`, `anArms` run a block forward from a set of facts: an atom adds what it implies
(`pinAtom`), a call what its callee pins of its arguments (`sm`), a `ret` what the caller pins of
the returned values (`rp0`), and branches keep what every arm gives (`meetO`). `an1_sound`,
`anL_sound`: the facts hold on every path that falls through or returns.

`chkL` collects the values a body cannot show fresh-slot shaped (`badOf`): a placed write's second
cell at byte `0` is a need of its block, which the block's exits must give (else it is bad), a
placed write's cells at any other byte are bad, and so are a call's returned values its callee
requires (`rp`) that the exits do not give. `badOf` checks after `passes` forward passes, each from
the facts the one before gives at the return. `valid_sound`: on a valid tree, every placed write
outside the bad values is at byte `0` with a canonical second cell (`PlacedOk`), and every call
returns canonical values where its callee requires them (`CallOk`). `paramPins`: the argument
positions a function pins on every path (`paramPins_sound`), a caller's `sm`. `insts_parent`: an
instance of a valid tree other than its root is a taken call's callee of another instance.
-/

namespace LeanVM.Guest.Functions.Sig.PlacedZero

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Value.Keccak (SlotTail ValReads keccakInput_val keccakInput_noVal)

@[expose] public section

/-! ## Sets of values -/

/-- A value of the renumbered IR: no position and tag `0`, named by its index. -/
def flat (v : V) : Bool := v.path.isEmpty && v.tag == 0

/-- Set `S` holds `v`: `v` is flat and bit `v.idx` of `S` is set. -/
def has (S : ℕ) (v : V) : Bool := flat v && S.testBit v.idx

/-- `S` with `v`, when `v` is flat. -/
def put (S : ℕ) (v : V) : ℕ := if flat v then S ||| 1 <<< v.idx else S

/-- `S` with the values of a list. -/
def putList (S : ℕ) : List V → ℕ
  | [] => S
  | v :: vs => putList (put S v) vs

/-- `S` holds every value of `T`'s bits. -/
def sub (T S : ℕ) : Bool := T &&& S == T

theorem flat_eq {v w : V} (hv : flat v = true) (hw : flat w = true) (h : v.idx = w.idx) : v = w := by
  obtain ⟨p, t, i⟩ := v
  obtain ⟨p', t', i'⟩ := w
  simp only [flat, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hv hw
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨rfl, rfl⟩ := hw
  simp only at h
  rw [h]

theorem testBit_shift_one (i j : ℕ) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem has_put {S : ℕ} {w v : V} (h : has (put S w) v = true) : has S v = true ∨ v = w := by
  unfold has put at *
  split_ifs at h with hw
  · simp only [Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true, testBit_shift_one,
      decide_eq_true_eq] at h
    obtain ⟨hv, h | h⟩ := h
    · exact Or.inl (by simp [hv, h])
    · exact Or.inr (flat_eq hv hw h.symm)
  · exact Or.inl h

theorem has_put_self {S : ℕ} {v : V} (hv : flat v = true) : has (put S v) v = true := by
  simp [has, put, hv, Nat.testBit_or]

theorem has_put_of {S : ℕ} {w v : V} (h : has S v = true) : has (put S w) v = true := by
  unfold has put at *
  split_ifs
  · simp only [Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, Or.inl h.2⟩
  · exact h

theorem has_putList {v : V} : ∀ {S : ℕ} {ws : List V}, has (putList S ws) v = true → has S v = true ∨ v ∈ ws
  | _, [], h => Or.inl h
  | S, w :: ws, h => by
      rcases has_putList (S := put S w) h with h | h
      · rcases has_put h with h | rfl
        · exact Or.inl h
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem has_putList_of {v : V} : ∀ {S : ℕ} {ws : List V}, has S v = true → has (putList S ws) v = true
  | _, [], h => h
  | _, _ :: _, h => by rw [putList]; exact has_putList_of (has_put_of h)

theorem has_putList_mem {v : V} (hv : flat v = true) :
    ∀ {S : ℕ} {ws : List V}, v ∈ ws → has (putList S ws) v = true
  | S, w :: ws, h => by
      rw [putList]
      rcases List.mem_cons.mp h with rfl | h
      · exact has_putList_of (has_put_self hv)
      · exact has_putList_mem hv h

theorem has_land {S T : ℕ} {v : V} (h : has (S &&& T) v = true) : has S v = true ∧ has T v = true := by
  simp only [has, Bool.and_eq_true, Nat.testBit_and] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩

theorem has_lor {S T : ℕ} {v : V} (h : has (S ||| T) v = true) : has S v = true ∨ has T v = true := by
  simp only [has, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at h ⊢
  rcases h.2 with h2 | h2
  · exact Or.inl ⟨h.1, h2⟩
  · exact Or.inr ⟨h.1, h2⟩

theorem has_of_sub {T S : ℕ} (hs : sub T S = true) {v : V} (h : has T v = true) : has S v = true := by
  simp only [sub, beq_iff_eq] at hs
  rw [← hs] at h
  exact (has_land h).2

theorem not_has_zero (v : V) : has 0 v = false := by simp [has]

/-! ## Canonical slots -/

instance : DecidablePred SlotTail := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem shiftRight_xor (a b : UInt64) : (a ^^^ b) >>> 16 = (a >>> 16) ^^^ (b >>> 16) := by
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.ushiftRight_xor_distrib]

theorem slotTail_add {a b : E} (ha : SlotTail a) (hb : SlotTail b) : SlotTail (a + b) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have h0 : (a + b).limb 0 = a.limb 0 + b.limb 0 := rfl
  have h1 : (a + b).limb 1 = a.limb 1 + b.limb 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [h0]
    show (K.lane (a.limb 0) ^^^ K.lane (b.limb 0)) >>> 16 = 0
    rw [shiftRight_xor, ha0, hb0]
    rfl
  · rw [h1, ha1, hb1]
    rfl

theorem slotTail_zero : SlotTail 0 := ⟨rfl, rfl⟩

/-! ## The facts a path gives -/

variable (rd : Reader) (σ : Val)

/-- The values of `S` hold canonical slot tails under `σ`. -/
def Pins (S : ℕ) : Prop := ∀ v, has S v = true → SlotTail (σ v)

variable {rd σ}

theorem pins_zero : Pins σ 0 := fun v h ↦ by rw [not_has_zero] at h; cases h

theorem pins_put {S : ℕ} {w : V} (hS : Pins σ S) (hw : SlotTail (σ w)) : Pins σ (put S w) := fun v h ↦ by
  rcases has_put h with h | rfl
  · exact hS v h
  · exact hw

theorem pins_putList {S : ℕ} (hS : Pins σ S) : ∀ {ws : List V}, (∀ w ∈ ws, SlotTail (σ w)) → Pins σ (putList S ws)
  | [], _ => hS
  | _ :: _, h => pins_putList (pins_put hS (h _ List.mem_cons_self)) fun w hw ↦ h w (List.mem_cons_of_mem _ hw)

theorem pins_land_left {S : ℕ} (T : ℕ) (h : Pins σ S) : Pins σ (S &&& T) := fun v hv ↦ h v (has_land hv).1

theorem pins_land_right (S : ℕ) {T : ℕ} (h : Pins σ T) : Pins σ (S &&& T) := fun v hv ↦ h v (has_land hv).2

theorem pins_lor {S T : ℕ} (h : Pins σ (S ||| T)) : Pins σ S ∧ Pins σ T :=
  ⟨fun v hv ↦ h v (by simp only [has, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at hv ⊢; exact ⟨hv.1, Or.inl hv.2⟩),
    fun v hv ↦ h v (by simp only [has, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at hv ⊢; exact ⟨hv.1, Or.inr hv.2⟩)⟩

theorem pins_of_sub {T S : ℕ} (hs : sub T S = true) (h : Pins σ S) : Pins σ T := fun v hv ↦ h v (has_of_sub hs hv)

/-! ## What an atom gives -/

/-- `S` with `v` when it is some value. -/
def putOpt (S : ℕ) : Option V → ℕ
  | some v => put S v
  | none => S

/-- **The facts an atom adds**: a constant's when it is a slot tail, a sum's of two, both of a copy's
values once one holds, a `KECCAK`'s second slot cells under `val` and all four slot cells without. -/
def pinAtom (S : ℕ) : Atom → ℕ
  | .const d c => if SlotTail c then put S d else S
  | .add d a b => if has S a && has S b then put S d else S
  | .copy d s => if has S d || has S s then put (put S d) s else S
  | .keccak ins _ f =>
    if f.val then putOpt (putOpt S ins[14]?) ins[16]?
    else putOpt (putOpt (putOpt (putOpt S ins[13]?) ins[14]?) ins[15]?) ins[16]?
  | _ => S

theorem pins_putOpt {S : ℕ} (h : Pins σ S) {o : Option V} (ho : ∀ v, o = some v → SlotTail (σ v)) :
    Pins σ (putOpt S o) := by
  cases o with
  | none => exact h
  | some v => exact pins_put h (ho v rfl)

theorem cellsOf_map {ins : List V} {k : ℕ} {v : V} (h : ins[k]? = some v) (hk : k < 17) :
    cellsOf (ins.map σ) ⟨k, hk⟩ = σ v := by
  simp [cellsOf, List.getD_eq_getElem?_getD, List.getElem?_map, h]

theorem pins_atom {S : ℕ} (hS : Pins σ S) {a : Atom} (ha : a.Holds rd σ) : Pins σ (pinAtom S a) := by
  cases a with
  | const d c =>
    simp only [pinAtom]
    split_ifs with hc
    · exact pins_put hS (by rw [show σ d = c from ha]; exact hc)
    · exact hS
  | add d a b =>
    simp only [pinAtom]
    split_ifs with hab
    · simp only [Bool.and_eq_true] at hab
      exact pins_put hS (by rw [show σ d = σ a + σ b from ha]; exact slotTail_add (hS a hab.1) (hS b hab.2))
    · exact hS
  | copy d s =>
    have he : σ d = σ s := ha
    simp only [pinAtom]
    split_ifs with hds
    · have hst : SlotTail (σ s) := by
        simp only [Bool.or_eq_true] at hds
        rcases hds with h | h
        · rw [← he]; exact hS d h
        · exact hS s h
      exact pins_put (pins_put hS (he ▸ hst)) hst
    · exact hS
  | keccak ins outs f =>
    obtain ⟨-, -, input, hin, -⟩ := ha
    simp only [pinAtom]
    split_ifs with hv
    · obtain ⟨hr, -⟩ := (keccakInput_val hv _ input).mp hin
      have h14 := hr.2.2.2.2.1
      have h16 := hr.2.2.2.2.2
      refine pins_putOpt (pins_putOpt hS fun v hv' ↦ ?_) fun v hv' ↦ ?_
      · have := cellsOf_map (σ := σ) hv' (by decide)
        exact this ▸ h14
      · have := cellsOf_map (σ := σ) hv' (by decide)
        exact this ▸ h16
    · have hv' : f.val = false := by simpa using hv
      obtain ⟨hz, -⟩ := (keccakInput_noVal hv' _ input).mp hin
      have hk : ∀ (k : ℕ) (hk : k < 4) (v : V), ins[13 + k]? = some v → SlotTail (σ v) := by
        intro k hk v h
        have := cellsOf_map (σ := σ) h (by omega)
        have hz' := hz ⟨k, hk⟩
        simp only [Fin.natAdd] at hz'
        rw [hz'] at this
        exact this ▸ slotTail_zero
      exact pins_putOpt (pins_putOpt (pins_putOpt (pins_putOpt hS (hk 0 (by decide)))
        (hk 1 (by decide))) (hk 2 (by decide))) (hk 3 (by decide))
  | _ => exact hS


/-! ## Outcomes -/

/-- The events of an outcome. -/
def outEvs : Out → List Ev
  | .fall es => es
  | .ret es _ => es
  | .stuck => []

theorem pre_fall {es es' : List Ev} {o : Out} (h : o.pre es = .fall es') : ∃ e, o = .fall e ∧ es' = es ++ e := by
  cases o <;> simp only [Out.pre, Out.fall.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem pre_ret {es es' : List Ev} {vs : List V} {o : Out} (h : o.pre es = .ret es' vs) :
    ∃ e, o = .ret e vs ∧ es' = es ++ e := by
  cases o <;> simp only [Out.pre, Out.ret.injEq, reduceCtorEq] at h
  exact ⟨_, by rw [h.2], h.1.symm⟩

theorem seq_ret {o k : Out} {es : List Ev} {vs : List V} (h : o.seq k = .ret es vs) :
    o = .ret es vs ∨ ∃ e1 e2, o = .fall e1 ∧ k = .ret e2 vs ∧ es = e1 ++ e2 := by
  cases o with
  | fall e1 =>
    obtain ⟨e2, hk, rfl⟩ := pre_ret h
    exact Or.inr ⟨e1, e2, rfl, hk, rfl⟩
  | ret e1 vs' => exact Or.inl h
  | stuck => cases h

/-- **The arm a path takes**, when it takes one. -/
theorem walkArms_arm {x : V} : ∀ {arms : List (List Stmt)} {j : ℕ} {o : Out}, walkArms σ x j arms = o →
    o ≠ .stuck → ∃ a ∈ arms, walk σ a = o
  | [], _, _, h, hs => by rw [walkArms] at h; exact absurd h.symm hs
  | a :: as, j, o, h, hs => by
      rw [walkArms] at h
      split_ifs at h
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, hw⟩ := walkArms_arm h hs
        exact ⟨b, List.mem_cons_of_mem _ hb, hw⟩

/-- **The callee a dispatch takes**, when it takes one. -/
theorem pick_call {x : V} {args rets : List V} : ∀ {fs : List FnId} {j : ℕ} {o : Out},
    pick σ x args rets j fs = o → o ≠ .stuck → ∃ f ∈ fs, o = .fall [.call f args rets]
  | [], _, _, h, hs => by rw [pick] at h; exact absurd h.symm hs
  | f :: fs, j, o, h, hs => by
      rw [pick] at h
      split_ifs at h
      · exact ⟨f, List.mem_cons_self, h.symm⟩
      · obtain ⟨g, hg, hw⟩ := pick_call h hs
        exact ⟨g, List.mem_cons_of_mem _ hg, hw⟩

/-! ## The forward analysis -/

/-- The facts two paths share. -/
def meetO : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (a &&& b)

theorem meetO_left {a : ℕ} (ha : Pins σ a) (b : Option ℕ) : ∃ y, meetO (some a) b = some y ∧ Pins σ y := by
  cases b with
  | none => exact ⟨a, rfl, ha⟩
  | some b => exact ⟨_, rfl, pins_land_left b ha⟩

theorem meetO_right (a : Option ℕ) {b : ℕ} (hb : Pins σ b) : ∃ y, meetO a (some b) = some y ∧ Pins σ y := by
  cases a with
  | none => exact ⟨b, rfl, hb⟩
  | some a => exact ⟨_, rfl, pins_land_right a hb⟩

variable (sm rp : FnId → List ℕ) (rp0 : List ℕ)

/-- A call's facts: its callee pins its arguments at `sm f`. -/
def stepCall (S : ℕ) (f : FnId) (args : List V) : ℕ := putList S ((sm f).filterMap (args[·]?))

/-- A `ret`'s facts: the caller pins the returned values at `rp0`. -/
def stepRet (S : ℕ) (vs : List V) : ℕ := putList S (rp0.filterMap (vs[·]?))

mutual
/-- **A statement's facts**, falling through and returning (`none`: it never does). -/
def an1 (S : ℕ) : Stmt → Option ℕ × Option ℕ
  | .atom a => (some (pinAtom S a), none)
  | .ite _ z n => (meetO (anL S z).1 (anL S n).1, meetO (anL S z).2 (anL S n).2)
  | .match_ _ arms => anArms S arms
  | .call f args _ => (some (stepCall sm S f args), none)
  | .callIf .. => (some S, none)
  | .dispatch .. => (some S, none)
  | .ret vs => (none, some (stepRet rp0 S vs))

/-- **A block's facts.** -/
def anL (S : ℕ) : List Stmt → Option ℕ × Option ℕ
  | [] => (some S, none)
  | x :: xs =>
    match (an1 S x).1 with
    | none => (none, (an1 S x).2)
    | some S1 => ((anL S1 xs).1, meetO (an1 S x).2 (anL S1 xs).2)

/-- **The arms' facts.** -/
def anArms (S : ℕ) : List (List Stmt) → Option ℕ × Option ℕ
  | [] => (none, none)
  | a :: as => (meetO (anL S a).1 (anArms S as).1, meetO (anL S a).2 (anArms S as).2)
end

variable (rd σ)

/-- An event holds, and a call's callee pins its arguments at `sm`. -/
def EvOk (e : Ev) : Prop :=
  e.Holds rd σ ∧ ∀ f args rets, e = .call f args rets → ∀ k ∈ sm f, ∀ v, args[k]? = some v → SlotTail (σ v)

/-- The caller pins the returned values at `rp0`. -/
def RetOk (vs : List V) : Prop := ∀ k ∈ rp0, ∀ v, vs[k]? = some v → SlotTail (σ v)

variable {rd σ sm rp0}

theorem pins_stepCall {S : ℕ} (hS : Pins σ S) {f : FnId} {args rets : List V}
    (he : EvOk rd σ sm (.call f args rets)) : Pins σ (stepCall sm S f args) :=
  pins_putList hS fun w hw ↦ by
    obtain ⟨k, hk, hkw⟩ := List.mem_filterMap.mp hw
    exact he.2 f args rets rfl k hk w hkw

theorem pins_stepRet {S : ℕ} (hS : Pins σ S) {vs : List V} (h : RetOk σ rp0 vs) : Pins σ (stepRet rp0 S vs) :=
  pins_putList hS fun w hw ↦ by
    obtain ⟨k, hk, hkw⟩ := List.mem_filterMap.mp hw
    exact h k hk w hkw

/-- The analysis' conclusion on a path: its fall-through and return facts. -/
def AnOk (σ : Val) (rp0 : List ℕ) (p : Option ℕ × Option ℕ) (o : Out) : Prop :=
  (∀ es, o = .fall es → ∃ S', p.1 = some S' ∧ Pins σ S') ∧
    (∀ es vs, o = .ret es vs → RetOk σ rp0 vs → ∃ S', p.2 = some S' ∧ Pins σ S')

mutual
/-- **A statement's facts hold** on its paths whose events hold. -/
theorem an1_sound : ∀ (x : Stmt) {S : ℕ}, Pins σ S → (∀ e ∈ (outEvs (walk1 σ x)), EvOk rd σ sm e) →
    AnOk σ rp0 (an1 sm rp0 S x) (walk1 σ x)
  | .atom a, S, hS, he => by
      refine ⟨fun es _ ↦ ⟨_, rfl, pins_atom hS (he (.atom a) (by simp [walk1, outEvs])).1⟩, fun es vs h ↦ ?_⟩
      simp [walk1] at h
  | .ite c z n, S, hS, he => by
      have hz := anL_sound z hS
      have hn := anL_sound n hS
      have hwe : walk1 σ (.ite c z n) = (if σ c = 0 then walk σ z else walk σ n).pre [.inK c] := by rw [walk1]
      rw [hwe] at he ⊢
      refine ⟨fun es h ↦ ?_, fun es vs h hr ↦ ?_⟩
      · obtain ⟨e, he', rfl⟩ := pre_fall h
        have hev : ∀ x ∈ e, EvOk rd σ sm x := fun x hx ↦ he x (by rw [h]; simp [outEvs, hx])
        split_ifs at he' with hc
        · obtain ⟨S', h1, h2⟩ := (hz (by rw [he']; exact hev)).1 e he'
          simp only [an1, h1]
          exact meetO_left h2 _
        · obtain ⟨S', h1, h2⟩ := (hn (by rw [he']; exact hev)).1 e he'
          simp only [an1, h1]
          exact meetO_right _ h2
      · obtain ⟨e, he', rfl⟩ := pre_ret h
        have hev : ∀ x ∈ e, EvOk rd σ sm x := fun x hx ↦ he x (by rw [h]; simp [outEvs, hx])
        split_ifs at he' with hc
        · obtain ⟨S', h1, h2⟩ := (hz (by rw [he']; exact hev)).2 e vs he' hr
          simp only [an1, h1]
          exact meetO_left h2 _
        · obtain ⟨S', h1, h2⟩ := (hn (by rw [he']; exact hev)).2 e vs he' hr
          simp only [an1, h1]
          exact meetO_right _ h2
  | .match_ x arms, S, hS, he => by
      rw [walk1] at he ⊢
      simp only [an1]
      exact anArms_sound x arms 0 hS he
  | .call f args rets, S, hS, he => by
      refine ⟨fun es _ ↦ ⟨_, rfl, pins_stepCall hS (he (.call f args rets) (by simp [walk1, outEvs]))⟩, fun es vs h ↦ ?_⟩
      simp [walk1] at h
  | .callIf c f args, S, hS, _ => by
      refine ⟨fun es _ ↦ ⟨S, rfl, hS⟩, fun es vs h ↦ ?_⟩
      simp [walk1] at h
  | .dispatch x fs args rets, S, hS, _ => by
      refine ⟨fun es _ ↦ ⟨S, rfl, hS⟩, fun es vs h ↦ ?_⟩
      rw [walk1] at h
      obtain ⟨f, -, hf⟩ := pick_call h (by simp)
      cases hf
  | .ret vs, S, hS, _ => by
      refine ⟨fun es h ↦ by simp [walk1] at h, fun es vs' h hr ↦ ?_⟩
      simp only [walk1, Out.ret.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨_, rfl, pins_stepRet hS hr⟩

/-- **A block's facts hold** on its paths whose events hold. -/
theorem anL_sound : ∀ (ss : List Stmt) {S : ℕ}, Pins σ S → (∀ e ∈ (outEvs (walk σ ss)), EvOk rd σ sm e) →
    AnOk σ rp0 (anL sm rp0 S ss) (walk σ ss)
  | [], S, hS, _ => ⟨fun _ _ ↦ ⟨S, rfl, hS⟩, fun es vs h ↦ by simp [walk] at h⟩
  | x :: xs, S, hS, he => by
      have hw : walk σ (x :: xs) = (walk1 σ x).seq (walk σ xs) := by rw [walk]
      rw [hw] at he ⊢
      refine ⟨fun es h ↦ ?_, fun es vs h hr ↦ ?_⟩
      · obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
        have he1 : ∀ e ∈ (outEvs (walk1 σ x)), EvOk rd σ sm e := fun e hm ↦ he e (by rw [h, h1] at *; simp_all [outEvs])
        have he2 : ∀ e ∈ (outEvs (walk σ xs)), EvOk rd σ sm e := fun e hm ↦ he e (by rw [h, h2] at *; simp_all [outEvs])
        obtain ⟨S1, hS1, hp1⟩ := (an1_sound x hS he1).1 e1 h1
        obtain ⟨S2, hS2, hp2⟩ := (anL_sound xs hp1 he2).1 e2 h2
        simp only [anL, hS1]
        exact ⟨S2, hS2, hp2⟩
      · rcases seq_ret h with h1 | ⟨e1, e2, h1, h2, rfl⟩
        · have he1 : ∀ e ∈ (outEvs (walk1 σ x)), EvOk rd σ sm e := fun e hm ↦ he e (by rw [h, ← h1]; exact hm)
          obtain ⟨S1, hS1, hp1⟩ := (an1_sound x hS he1).2 es vs h1 hr
          simp only [anL]
          cases hx : (an1 sm rp0 S x).1 with
          | none => exact ⟨S1, hS1, hp1⟩
          | some S0 => simp only [hS1]; exact meetO_left hp1 _
        · have he1 : ∀ e ∈ (outEvs (walk1 σ x)), EvOk rd σ sm e := fun e hm ↦ he e (by rw [h, h1] at *; simp_all [outEvs])
          have he2 : ∀ e ∈ (outEvs (walk σ xs)), EvOk rd σ sm e := fun e hm ↦ he e (by rw [h, h2] at *; simp_all [outEvs])
          obtain ⟨S1, hS1, hp1⟩ := (an1_sound x hS he1).1 e1 h1
          obtain ⟨S2, hS2, hp2⟩ := (anL_sound xs hp1 he2).2 e2 vs h2 hr
          simp only [anL, hS1, hS2]
          exact meetO_right _ hp2

/-- **The arms' facts hold** on the arm a path takes. -/
theorem anArms_sound (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {S : ℕ}, Pins σ S →
    (∀ e ∈ (outEvs (walkArms σ x j arms)), EvOk rd σ sm e) → AnOk σ rp0 (anArms sm rp0 S arms) (walkArms σ x j arms)
  | [], j, S, _, _ => ⟨fun es h ↦ by simp [walkArms] at h, fun es vs h ↦ by simp [walkArms] at h⟩
  | a :: as, j, S, hS, he => by
      have hw : walkArms σ x j (a :: as) = if σ x = ofK (addressOfIndex j) then walk σ a
          else walkArms σ x (j + 1) as := by rw [walkArms]
      rw [hw] at he ⊢
      split_ifs at he ⊢
      · have h := anL_sound a hS he
        refine ⟨fun es h1 ↦ ?_, fun es vs h1 hr ↦ ?_⟩
        · obtain ⟨S', h2, h3⟩ := h.1 es h1
          simp only [anArms, h2]
          exact meetO_left h3 _
        · obtain ⟨S', h2, h3⟩ := h.2 es vs h1 hr
          simp only [anArms, h2]
          exact meetO_left h3 _
      · have h := anArms_sound x as (j + 1) hS he
        refine ⟨fun es h1 ↦ ?_, fun es vs h1 hr ↦ ?_⟩
        · obtain ⟨S', h2, h3⟩ := h.1 es h1
          simp only [anArms, h2]
          exact meetO_right _ h3
        · obtain ⟨S', h2, h3⟩ := h.2 es vs h1 hr
          simp only [anArms, h2]
          exact meetO_right _ h3
end


/-! ## The check -/

/-- A need or a bad value: a placed write's (`false`) or a call's returned one (`true`). -/
abbrev Tag := V × Bool

/-- The returned values a callee `f` requires its caller to pin (`rp f`). -/
def retsNeed (f : FnId) (rets : List V) : List Tag := ((rp f).filterMap (rets[·]?)).map (·, true)

/-- The frame cells a value may name: `2^30`. -/
abbrev farBound : ℕ := 1073741824

/-- A placed atom's cells past the frame's `2^30` words, bad. -/
def farOuts (outs : List V) : List Tag := (outs.filter fun v ↦ !Nat.blt v.idx farBound).map (·, false)

/-- A placed atom's needs: the second cell of a write at byte `0`; a write at any other byte has its cells bad. -/
def placedNeed (nF : List Tag) : Atom → List Tag × List Tag
  | .keccak _ outs f =>
    match f.place with
    | none => (nF, [])
    | some c =>
      if c.val = 0 then (match outs[1]? with | some v => ((v, false) :: nF, farOuts outs) | none => (nF, farOuts outs))
      else (nF, outs.map (·, false) ++ farOuts outs)
  | _ => (nF, [])

mutual
/-- **A statement's check** from the facts `S`, the block's needs so far `nF` and those of the blocks around
it `nR` (a `ret` exits them all): the block's needs after it and the values found bad. -/
def chk1 (sm rp : FnId → List ℕ) (rp0 : List ℕ) (S : ℕ) (nF nR : List Tag) : Stmt → List Tag × List Tag
  | .atom a => placedNeed nF a
  | .ite _ z n => (nF, chkL sm rp rp0 S [] (nF ++ nR) z ++ chkL sm rp rp0 S [] (nF ++ nR) n)
  | .match_ _ arms => (nF, chkArms sm rp rp0 S (nF ++ nR) arms)
  | .call f _ rets => (retsNeed rp f rets ++ nF, [])
  | .callIf .. => (nF, [])
  | .dispatch _ fs _ rets => (nF, fs.flatMap fun f ↦ retsNeed rp f rets)
  | .ret vs => (nF, (nF ++ nR).filter fun p ↦ !has (stepRet rp0 S vs) p.1)

/-- **A block's check**: each statement's, then the needs its exit's facts do not give. -/
def chkL (sm rp : FnId → List ℕ) (rp0 : List ℕ) (S : ℕ) (nF nR : List Tag) : List Stmt → List Tag
  | [] => nF.filter fun p ↦ !has S p.1
  | x :: xs =>
    (chk1 sm rp rp0 S nF nR x).2 ++
      match (an1 sm rp0 S x).1 with
      | some S1 => chkL sm rp rp0 S1 (chk1 sm rp rp0 S nF nR x).1 nR xs
      | none => []

/-- **The arms' checks.** -/
def chkArms (sm rp : FnId → List ℕ) (rp0 : List ℕ) (S : ℕ) (nR : List Tag) : List (List Stmt) → List Tag
  | [] => []
  | a :: as => chkL sm rp rp0 S [] nR a ++ chkArms sm rp rp0 S nR as
end

variable (σ) (B : List Tag)

/-- Needs outside `B` hold. -/
def NeedOk (n : List Tag) : Prop := ∀ p ∈ n, p ∉ B → SlotTail (σ p.1)

/-- **A path's placed writes outside `B`** are at byte `0`, their second cells canonical slot tails. -/
def PlacedOk (es : List Ev) : Prop :=
  ∀ ins outs f, Ev.atom (.keccak ins outs f) ∈ es → ∀ c, f.place = some c →
    ∀ j v, outs[j]? = some v → (v, false) ∉ B → c.val = 0 ∧ (j = 1 → SlotTail (σ v)) ∧ v.idx < farBound

/-- **A path's calls' returned values outside `B`** that their callees require (`rp`) are canonical slot tails. -/
def CallOk (es : List Ev) : Prop :=
  ∀ f args rets, Ev.call f args rets ∈ es → ∀ k ∈ rp f, ∀ v, rets[k]? = some v → (v, true) ∉ B → SlotTail (σ v)

variable {σ B rp}

theorem needOk_nil : NeedOk σ B [] := fun _ h ↦ by cases h

theorem needOk_append {a b : List Tag} : NeedOk σ B (a ++ b) ↔ NeedOk σ B a ∧ NeedOk σ B b := by
  simp only [NeedOk, List.mem_append]
  exact ⟨fun h ↦ ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩,
    fun h v hv ↦ hv.elim (h.1 v) (h.2 v)⟩

theorem placedOk_append {a b : List Ev} (ha : PlacedOk σ B a) (hb : PlacedOk σ B b) : PlacedOk σ B (a ++ b) :=
  fun ins outs f h ↦ (List.mem_append.mp h).elim (ha ins outs f) (hb ins outs f)

theorem callOk_append {a b : List Ev} (ha : CallOk σ rp B a) (hb : CallOk σ rp B b) : CallOk σ rp B (a ++ b) :=
  fun f args rets h ↦ (List.mem_append.mp h).elim (ha f args rets) (hb f args rets)

theorem placedOk_nonAtom {e : Ev} (he : ∀ a, e ≠ .atom a) : PlacedOk σ B [e] := fun ins outs f h ↦ by
  rw [List.mem_singleton] at h
  exact absurd h.symm (he _)

theorem callOk_nonCall {e : Ev} (he : ∀ f args rets, e ≠ .call f args rets) : CallOk σ rp B [e] :=
  fun f args rets h ↦ by
    rw [List.mem_singleton] at h
    exact absurd h.symm (he _ _ _)

theorem needOk_filter {n : List Tag} {S : ℕ} (hS : Pins σ S) (hB : ∀ p ∈ n.filter fun p ↦ !has S p.1, p ∈ B) :
    NeedOk σ B n := fun p hp hpB ↦ by
  cases h : has S p.1
  · exact absurd (hB p (List.mem_filter.mpr ⟨hp, by simp [h]⟩)) hpB
  · exact hS p.1 h

/-- The check's conclusion on a path from the needs `nF`, `nR`: on falling through, `nF'` gives `nF`; on
returning, `nF` and `nR` hold; the path's placed writes and calls. -/
def ChkOk (σ : Val) (rp : FnId → List ℕ) (rp0 : List ℕ) (B nF nR nF' : List Tag) (o : Out) : Prop :=
  (∀ es, o = .fall es → NeedOk σ B nF' → NeedOk σ B nF ∧ PlacedOk σ B es ∧ CallOk σ rp B es) ∧
    (∀ es vs, o = .ret es vs → RetOk σ rp0 vs →
      NeedOk σ B nF ∧ NeedOk σ B nR ∧ PlacedOk σ B es ∧ CallOk σ rp B es)

/-- The block's form of `ChkOk`: on falling through, `nF` holds. -/
def ChkOkL (σ : Val) (rp : FnId → List ℕ) (rp0 : List ℕ) (B nF nR : List Tag) (o : Out) : Prop :=
  (∀ es, o = .fall es → NeedOk σ B nF ∧ PlacedOk σ B es ∧ CallOk σ rp B es) ∧
    (∀ es vs, o = .ret es vs → RetOk σ rp0 vs →
      NeedOk σ B nF ∧ NeedOk σ B nR ∧ PlacedOk σ B es ∧ CallOk σ rp B es)

theorem farOuts_mem {outs : List V} {v : V} (hv : v ∈ outs) (h : (v, false) ∉ farOuts outs) : v.idx < farBound := by
  by_contra hc
  refine h (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, ?_⟩, rfl⟩)
  rw [Bool.not_eq_true']
  cases hb : Nat.blt v.idx farBound
  · rfl
  · exact absurd (Nat.blt_eq.mp hb) hc

theorem placedNeed_ok {nF : List Tag} {a : Atom} (hB : ∀ p ∈ (placedNeed nF a).2, p ∈ B)
    (h : NeedOk σ B (placedNeed nF a).1) : NeedOk σ B nF ∧ PlacedOk σ B [.atom a] := by
  cases a with
  | keccak ins outs f =>
    have hp : PlacedOk σ B [.atom (.keccak ins outs f)] → NeedOk σ B nF ∧ _ := fun hp ↦ ⟨?_, hp⟩
    · refine hp ?_
      intro ins' outs' f' hm c hc j v hv hvB
      simp only [List.mem_singleton, Ev.atom.injEq, Atom.keccak.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      have hvm := List.mem_of_getElem? hv
      simp only [placedNeed, hc] at hB h
      split_ifs at hB h with h0
      · have hB' : ∀ p ∈ farOuts outs', p ∈ B := by split at hB <;> exact hB
        refine ⟨h0, fun hj ↦ ?_, farOuts_mem hvm fun hm ↦ hvB (hB' (v, false) hm)⟩
        subst hj
        simp only [hv] at h
        exact h (v, false) List.mem_cons_self hvB
      · exact absurd (hB (v, false) (List.mem_append_left _ (List.mem_map.mpr ⟨v, hvm, rfl⟩))) hvB
    · simp only [placedNeed] at h
      cases hf : f.place with
      | none => simpa [hf] using h
      | some c =>
        simp only [hf] at h
        split_ifs at h
        · cases h1 : outs[1]? with
          | none => simpa [h1] using h
          | some v => simp only [h1] at h; exact fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
        · exact h
  | _ => exact ⟨by simpa [placedNeed] using h, fun _ _ _ hm ↦ (by simp at hm)⟩

theorem mem_chkArms {S : ℕ} {nR : List Tag} {a : List Stmt} :
    ∀ {arms : List (List Stmt)}, a ∈ arms → ∀ v ∈ chkL sm rp rp0 S [] nR a, v ∈ chkArms sm rp rp0 S nR arms
  | b :: bs, h, v, hv => by
      rw [chkArms, List.mem_append]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hv
      · exact Or.inr (mem_chkArms h v hv)

/-- A sub-block's conclusion as a statement's, its needs its own and the block's around it on a return. -/
theorem chkOk_sub {nF nR : List Tag} {o : Out} (h : ChkOkL σ rp rp0 B [] (nF ++ nR) o) :
    ChkOk σ rp rp0 B nF nR nF o := by
  refine ⟨fun es ho hn ↦ ⟨hn, (h.1 es ho).2⟩, fun es vs ho hr ↦ ?_⟩
  obtain ⟨-, h2, h3, h4⟩ := h.2 es vs ho hr
  exact ⟨(needOk_append.mp h2).1, (needOk_append.mp h2).2, h3, h4⟩

theorem chkOk_pre {nF nR nF' : List Tag} {o : Out} {e : Ev} (he : ∀ a, e ≠ .atom a)
    (hc : ∀ f args rets, e ≠ .call f args rets) (h : ChkOk σ rp rp0 B nF nR nF' o) :
    ChkOk σ rp rp0 B nF nR nF' (o.pre [e]) := by
  refine ⟨fun es ho hn ↦ ?_, fun es vs ho hr ↦ ?_⟩
  · obtain ⟨es', rfl, rfl⟩ := pre_fall ho
    obtain ⟨h1, h2, h3⟩ := h.1 es' rfl hn
    exact ⟨h1, placedOk_append (placedOk_nonAtom he) h2, callOk_append (callOk_nonCall hc) h3⟩
  · obtain ⟨es', rfl, rfl⟩ := pre_ret ho
    obtain ⟨h1, h2, h3, h4⟩ := h.2 es' vs rfl hr
    exact ⟨h1, h2, placedOk_append (placedOk_nonAtom he) h3, callOk_append (callOk_nonCall hc) h4⟩

mutual
/-- **A statement's check is sound** on its paths whose events hold, from facts that hold. -/
theorem chk1_sound : ∀ (x : Stmt) {S : ℕ} {nF nR : List Tag}, (∀ v ∈ (chk1 sm rp rp0 S nF nR x).2, v ∈ B) →
    Pins σ S → (∀ e ∈ (outEvs (walk1 σ x)), EvOk rd σ sm e) →
    ChkOk σ rp rp0 B nF nR (chk1 sm rp rp0 S nF nR x).1 (walk1 σ x)
  | .atom a, S, nF, nR, hB, _, _ => by
      refine ⟨fun es h hn ↦ ?_, fun es vs h ↦ by simp [walk1] at h⟩
      simp only [walk1, Out.fall.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := placedNeed_ok hB hn
      exact ⟨h1, h2, callOk_nonCall fun _ _ _ h ↦ (by cases h)⟩
  | .ite c z n, S, nF, nR, hB, hS, he => by
      have hwe : walk1 σ (.ite c z n) = (if σ c = 0 then walk σ z else walk σ n).pre [.inK c] := by rw [walk1]
      rw [hwe] at he ⊢
      simp only [chk1] at hB ⊢
      refine chkOk_pre (fun _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) (chkOk_sub ?_)
      have he' : ∀ e ∈ (outEvs (if σ c = 0 then walk σ z else walk σ n)), EvOk rd σ sm e := fun e hm ↦ he e (by
        cases ho : (if σ c = 0 then walk σ z else walk σ n) <;> simp_all [Out.pre, outEvs])
      split_ifs at he' ⊢
      · exact chkL_sound z (fun v hv ↦ hB v (List.mem_append_left _ hv)) hS he'
      · exact chkL_sound n (fun v hv ↦ hB v (List.mem_append_right _ hv)) hS he'
  | .match_ x arms, S, nF, nR, hB, hS, he => by
      rw [walk1] at he ⊢
      simp only [chk1] at hB ⊢
      refine chkOk_sub ?_
      cases ho : walkArms σ x 0 arms with
      | stuck => exact ⟨fun es h ↦ (by cases h), fun es vs h ↦ (by cases h)⟩
      | fall es =>
        obtain ⟨a, ha, hw⟩ := walkArms_arm ho (by simp)
        have := chkL_sound a (fun v hv ↦ hB v (mem_chkArms ha v hv)) hS (by rw [hw, ← ho]; exact he)
        rw [hw] at this
        exact this
      | ret es vs =>
        obtain ⟨a, ha, hw⟩ := walkArms_arm ho (by simp)
        have := chkL_sound a (fun v hv ↦ hB v (mem_chkArms ha v hv)) hS (by rw [hw, ← ho]; exact he)
        rw [hw] at this
        exact this
  | .call f args rets, S, nF, nR, hB, _, _ => by
      refine ⟨fun es h hn ↦ ?_, fun es vs h ↦ ?_⟩
      swap
      · simp only [walk1, reduceCtorEq] at h
      simp only [walk1, Out.fall.injEq] at h
      subst h
      simp only [chk1] at hn
      refine ⟨(needOk_append.mp hn).2, placedOk_nonAtom fun _ h ↦ (by cases h), fun f' args' rets' hm k hk v hv hvB ↦ ?_⟩
      simp only [List.mem_singleton, Ev.call.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact (needOk_append.mp hn).1 (v, true) (List.mem_map.mpr ⟨v, List.mem_filterMap.mpr ⟨k, hk, hv⟩, rfl⟩) hvB
  | .callIf c f args, S, nF, nR, _, _, _ => by
      refine ⟨fun es h hn ↦ ?_, fun es vs h ↦ by simp [walk1] at h⟩
      simp only [walk1, Out.fall.injEq] at h
      subst h
      refine ⟨by simpa [chk1] using hn, fun ins outs f' hm ↦ by split_ifs at hm <;> simp at hm,
        fun f' args' rets' hm k _ v hv _ ↦ ?_⟩
      split_ifs at hm <;> simp only [List.mem_cons, reduceCtorEq, Ev.call.injEq, List.not_mem_nil, or_false,
        false_or] at hm
      obtain ⟨-, -, rfl⟩ := hm
      simp at hv
  | .dispatch x fs args rets, S, nF, nR, hB, _, _ => by
      rw [walk1]
      refine ⟨fun es h hn ↦ ?_, fun es vs h ↦ ?_⟩
      · obtain ⟨f, hf, he⟩ := pick_call h (by simp)
        simp only [Out.fall.injEq] at he
        subst he
        simp only [chk1] at hB hn
        refine ⟨hn, placedOk_nonAtom fun _ h ↦ (by cases h), fun f' args' rets' hm k hk v hv hvB ↦ ?_⟩
        simp only [List.mem_singleton, Ev.call.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact absurd (hB (v, true) (List.mem_flatMap.mpr ⟨f', hf, List.mem_map.mpr ⟨v, List.mem_filterMap.mpr ⟨k, hk, hv⟩, rfl⟩⟩)) hvB
      · obtain ⟨f, -, he⟩ := pick_call h (by simp)
        cases he
  | .ret vs, S, nF, nR, hB, hS, _ => by
      refine ⟨fun es h ↦ by simp [walk1] at h, fun es vs' h hr ↦ ?_⟩
      simp only [walk1, Out.ret.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [chk1] at hB
      have := needOk_filter (pins_stepRet hS hr) hB
      exact ⟨(needOk_append.mp this).1, (needOk_append.mp this).2, fun _ _ _ h ↦ (by cases h),
        fun _ _ _ h ↦ (by cases h)⟩

/-- **A block's check is sound** on its paths whose events hold, from facts that hold. -/
theorem chkL_sound : ∀ (ss : List Stmt) {S : ℕ} {nF nR : List Tag}, (∀ v ∈ chkL sm rp rp0 S nF nR ss, v ∈ B) →
    Pins σ S → (∀ e ∈ (outEvs (walk σ ss)), EvOk rd σ sm e) → ChkOkL σ rp rp0 B nF nR (walk σ ss)
  | [], S, nF, nR, hB, hS, _ => by
      refine ⟨fun es h ↦ ?_, fun es vs h ↦ by simp [walk] at h⟩
      simp only [walk, Out.fall.injEq] at h
      subst h
      exact ⟨needOk_filter hS hB, fun _ _ _ h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩
  | x :: xs, S, nF, nR, hB, hS, he => by
      have hw : walk σ (x :: xs) = (walk1 σ x).seq (walk σ xs) := by rw [walk]
      rw [hw] at he ⊢
      simp only [chkL] at hB
      have hB1 : ∀ v ∈ (chk1 sm rp rp0 S nF nR x).2, v ∈ B := fun v hv ↦ hB v (List.mem_append_left _ hv)
      cases h1 : walk1 σ x with
      | stuck => exact ⟨fun es h ↦ by simp [Out.seq] at h, fun es vs h ↦ by simp [Out.seq] at h⟩
      | ret e1 vs =>
        have he1 : ∀ e ∈ (outEvs (walk1 σ x)), EvOk rd σ sm e := fun e hm ↦ he e (by rw [h1] at hm ⊢; exact hm)
        have hc := (chk1_sound x hB1 hS he1).2 e1 vs h1
        refine ⟨fun es h ↦ by simp [Out.seq] at h, fun es vs' h hr ↦ ?_⟩
        simp only [Out.seq, Out.ret.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hc hr
      | fall e1 =>
        rw [h1] at he
        cases h2 : walk σ xs with
        | stuck => exact ⟨fun es h ↦ by simp [Out.seq, Out.pre] at h, fun es vs h ↦ by simp [Out.seq, Out.pre] at h⟩
        | fall e2 =>
          rw [h2] at he
          have he' : ∀ e ∈ e1 ++ e2, EvOk rd σ sm e := by simpa [Out.seq, Out.pre, outEvs] using he
          have he1 : ∀ e ∈ outEvs (walk1 σ x), EvOk rd σ sm e := by
            rw [h1]; exact fun e hm ↦ he' e (List.mem_append_left _ hm)
          have hc := (chk1_sound x hB1 hS he1).1 e1 h1
          obtain ⟨S1, hS1, hp1⟩ := (an1_sound (rp0 := rp0) x hS he1).1 e1 h1
          simp only [hS1] at hB
          have hl := chkL_sound xs (fun v hv ↦ hB v (List.mem_append_right _ hv)) hp1
            (by rw [h2]; exact fun e hm ↦ he' e (List.mem_append_right _ hm))
          rw [h2] at hl
          refine ⟨fun es h ↦ ?_, fun es vs h ↦ by simp [Out.seq, Out.pre] at h⟩
          simp only [Out.seq, Out.pre, Out.fall.injEq] at h
          subst h
          obtain ⟨n1, p2, c2⟩ := hl.1 e2 rfl
          obtain ⟨n0, p1, c1⟩ := hc n1
          exact ⟨n0, placedOk_append p1 p2, callOk_append c1 c2⟩
        | ret e2 vs =>
          rw [h2] at he
          have he' : ∀ e ∈ e1 ++ e2, EvOk rd σ sm e := by simpa [Out.seq, Out.pre, outEvs] using he
          have he1 : ∀ e ∈ outEvs (walk1 σ x), EvOk rd σ sm e := by
            rw [h1]; exact fun e hm ↦ he' e (List.mem_append_left _ hm)
          have hc := (chk1_sound x hB1 hS he1).1 e1 h1
          obtain ⟨S1, hS1, hp1⟩ := (an1_sound (rp0 := rp0) x hS he1).1 e1 h1
          simp only [hS1] at hB
          have hl := chkL_sound xs (fun v hv ↦ hB v (List.mem_append_right _ hv)) hp1
            (by rw [h2]; exact fun e hm ↦ he' e (List.mem_append_right _ hm))
          rw [h2] at hl
          refine ⟨fun es h ↦ by simp [Out.seq, Out.pre] at h, fun es vs' h hr ↦ ?_⟩
          simp only [Out.seq, Out.pre, Out.ret.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n1, nr, p2, c2⟩ := hl.2 e2 vs rfl hr
          obtain ⟨n0, p1, c1⟩ := hc n1
          exact ⟨n0, nr, placedOk_append p1 p2, callOk_append c1 c2⟩
end


/-! ## A function's body -/

/-- **`n` passes of the analysis** over a body, each from the facts the one before gives at the return. -/
def passes (sm : FnId → List ℕ) (rp0 : List ℕ) (body : List Stmt) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((anL sm rp0 (passes sm rp0 body n) body).2).getD 0

/-- **The values found bad** in a body after `n` passes. -/
def badOf (sm rp : FnId → List ℕ) (rp0 : List ℕ) (n : ℕ) (body : List Stmt) : List Tag := chkL sm rp rp0 (passes sm rp0 body n) [] [] body

theorem passes_sound {body : List Stmt} {es : List Ev} {vs : List V} (hw : walk σ body = .ret es vs)
    (he : ∀ e ∈ es, EvOk rd σ sm e) (hr : RetOk σ rp0 vs) : ∀ n, Pins σ (passes sm rp0 body n)
  | 0 => pins_zero
  | n + 1 => by
      obtain ⟨S', h1, h2⟩ := (anL_sound (rp0 := rp0) body (passes_sound hw he hr n) (by rw [hw]; exact he)).2 es vs hw hr
      rw [passes, h1]
      exact h2

/-- **A body's placed writes and calls outside its bad values**, on a path that returns. -/
theorem body_sound {body : List Stmt} {es : List Ev} {vs : List V} (n : ℕ) (hw : walk σ body = .ret es vs)
    (he : ∀ e ∈ es, EvOk rd σ sm e) (hr : RetOk σ rp0 vs) :
    PlacedOk σ (badOf sm rp rp0 n body) es ∧ CallOk σ rp (badOf sm rp rp0 n body) es := by
  have h := chkL_sound (B := badOf sm rp rp0 n body) body (fun v hv ↦ hv) (passes_sound hw he hr n)
    (by rw [hw]; exact he)
  rw [hw] at h
  obtain ⟨-, -, h1, h2⟩ := h.2 es vs rfl hr
  exact ⟨h1, h2⟩

/-! ## Valid trees -/

/-- **The callees pin their arguments at `sm`**: on every valid tree of `f`. -/
def SmOk (P : Core.Program) (rd : Reader) (sm : FnId → List ℕ) : Prop :=
  ∀ (t : Tree) args rets, t.Valid P rd args rets → ∀ k ∈ sm t.name, ∀ w, args[k]? = some w → SlotTail w

theorem mem_calls {es : List Ev} {f : FnId} {args rets : List V} (h : Ev.call f args rets ∈ es) :
    (⟨f, args, rets, true⟩ : Call) ∈ calls es :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **A call taken has its valid callee.** -/
theorem kidsValid_mem {P : Core.Program} : ∀ {cs : List Call} {ks : List Tree}, Tree.KidsValid P rd σ cs ks →
    ∀ c ∈ cs, c.taken = true → ∃ k : Tree, k.name = c.f ∧ k.Valid P rd (c.args.map σ) (c.rets.map σ)
  | [], [], _, c, hc, _ => by cases hc
  | c :: cs, k :: ks, ⟨hn, hv, hks⟩, c', hc', ht => by
      rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [ite_eq_left ht] at hv
        exact ⟨k, hn, hv⟩
      · exact kidsValid_mem hks c' hc' ht
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem events_node {P : Core.Program} {f : FnId} {bufs : List ℕ} {kids : List Tree} {fn : Fn}
    (hf : P.find? f = some fn) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    (Tree.node f σ bufs kids).events P = es := by
  simp [Tree.events, Tree.name, Tree.val, hf, hw]

/-- **A valid tree's placed writes and calls outside its function's bad values**, when its caller pins the
returned values at `rp0`. -/
theorem valid_sound {P : Core.Program} {f : FnId} {fn : Fn} (hf : P.find? f = some fn) (n : ℕ)
    (hsm : SmOk P rd sm) {bufs : List ℕ} {kids : List Tree} {args rets : List E}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hpre : ∀ k ∈ rp0, ∀ w, rets[k]? = some w → SlotTail w) :
    PlacedOk σ (badOf sm rp rp0 n fn.body) ((Tree.node f σ bufs kids).events P) ∧
      CallOk σ rp (badOf sm rp rp0 n fn.body) ((Tree.node f σ bufs kids).events P) := by
  obtain ⟨fn', hf', -, es, vs, hw, hret, hh, hkv⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  rw [events_node hf hw]
  refine body_sound n hw (fun e he ↦ ⟨hh e he, fun g cargs crets hc k hk w hkw ↦ ?_⟩) fun k hk w hw' ↦ ?_
  · subst hc
    obtain ⟨t, htn, htv⟩ := kidsValid_mem hkv _ (mem_calls he) rfl
    have := hsm t _ _ htv k (by rw [htn]; exact hk) (σ w) (by simp [List.getElem?_map, hkw])
    exact this
  · exact hpre k hk (σ w) (by rw [← hret]; simp [List.getElem?_map, hw'])

/-- **The argument positions a body pins on every path**, `rp0` empty. -/
def paramPins (sm : FnId → List ℕ) (n : ℕ) (fn : Fn) : List ℕ :=
  (List.range fn.params.length).filter fun k ↦
    match fn.params[k]? with
    | some v => has (passes sm [] fn.body n) v
    | none => false

/-- **A function pins its arguments at `paramPins`**: the callees' `sm` of its callers. -/
theorem paramPins_sound {P : Core.Program} {f : FnId} {fn : Fn} (hf : P.find? f = some fn) (n : ℕ)
    (hsm : SmOk P rd sm) {t : Tree} {args rets : List E} (hv : t.Valid P rd args rets) (hn : t.name = f) :
    ∀ k ∈ paramPins sm n fn, ∀ w, args[k]? = some w → SlotTail w := by
  intro k hk w hw
  cases t with
  | phantom => exact hv.elim
  | node f' σ' bufs kids =>
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', hpar, es, vs, hwk, -, hh, hks⟩ := hv
    obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
    have hP := passes_sound (σ := σ') (sm := sm) (rp0 := []) hwk
      (fun e he ↦ ⟨hh e he, fun g cargs crets hc k hk w hkw ↦ by
        subst hc
        obtain ⟨t, htn, htv⟩ := kidsValid_mem hks _ (mem_calls he) rfl
        exact hsm t _ _ htv k (by rw [htn]; exact hk) (σ' w) (by simp [List.getElem?_map, hkw])⟩)
      (fun _ h ↦ by cases h) n
    simp only [paramPins, List.mem_filter, List.mem_range] at hk
    obtain ⟨-, hk⟩ := hk
    cases hpk : fn.params[k]? with
    | none => simp [hpk] at hk
    | some v =>
      rw [hpk] at hk
      rw [← hpar, List.getElem?_map, hpk, Option.map_some, Option.some.injEq] at hw
      exact hw ▸ hP v hk

/-! ## The caller of an instance -/

section Parent

variable {P : Core.Program} {fs : FnId → ℕ} {lp : FnId → Bool} {H : Inst → ℕ → E × E}

/-- **`I` has its caller among `Is`**: an instance of a valid tree with a call taken among its path's events, `I`
valid on the call's argument and returned values. -/
def HasParent (P : Core.Program) (rd : Reader) (Is : List Inst) (I : Inst) : Prop :=
  ∃ J ∈ Is, ∃ g σ' bufs kids args rets, J.t = .node g σ' bufs kids ∧ J.t.Valid P rd args rets ∧
    ∃ c ∈ calls (J.t.events P), c.taken = true ∧ I.t.name = c.f ∧
      I.t.Valid P rd (c.args.map σ') (c.rets.map σ')

theorem HasParent.mono {Is Is' : List Inst} {I : Inst} (h : HasParent P rd Is I) (hs : ∀ J ∈ Is, J ∈ Is') :
    HasParent P rd Is' I := by
  obtain ⟨J, hJ, rest⟩ := h
  exact ⟨J, hs J hJ, rest⟩

mutual
/-- **Every instance of a valid tree but its root has its caller** among the tree's instances. -/
theorem insts_parent : ∀ (t : Tree) (p : ℕ × ℕ) (hdr : E × E) {args rets : List E},
    t.Valid P rd args rets → ∀ I ∈ t.insts fs lp H p hdr, (∃ f σ bufs kids, I.t = .node f σ bufs kids) →
      I.t = t ∨ HasParent P rd (t.insts fs lp H p hdr) I
  | .node f σ bufs kids, p, hdr, args, rets, hv, I, hI, hn => by
      rw [insts_node, List.mem_cons] at hI
      rcases hI with rfl | hI
      · exact Or.inl rfl
      · have hv0 := hv
        obtain ⟨fn, hf, hpar, es, vs, hw, hret, hh, hk⟩ := hv
        rcases instsKids_parent kids σ (calls es) _ 0 _ hk I hI hn with ⟨c, hc, ht, hname, hcv⟩ | h
        · obtain ⟨I0, rest, heq, hI0, -⟩ := head_insts (fs := fs) (lp := lp) (H := H) (Tree.node f σ bufs kids) p hdr
          refine Or.inr ⟨I0, by rw [heq]; exact List.mem_cons_self, f, σ, bufs, kids, args, rets, hI0,
            hI0 ▸ hv0, c, ?_, ht, hname, hcv⟩
          rw [hI0, events_node hf hw]
          exact hc
        · exact Or.inr (h.mono fun J hJ ↦ by rw [insts_node]; exact List.mem_cons_of_mem _ hJ)
  | .phantom .., _, _, _, _, hv, _, _, _ => hv.elim

/-- `insts_parent` for the callees: a callee's root has its call among `cs`. -/
theorem instsKids_parent : ∀ (ks : List Tree) (σ : Val) (cs : List Call) (I0 : Inst) (j : ℕ) (ps : List (ℕ × ℕ)),
    Tree.KidsValid P rd σ cs ks → ∀ I ∈ Tree.instsKids fs lp H I0 j ps ks,
      (∃ f σ bufs kids, I.t = .node f σ bufs kids) →
      (∃ c ∈ cs, c.taken = true ∧ I.t.name = c.f ∧ I.t.Valid P rd (c.args.map σ) (c.rets.map σ)) ∨
        HasParent P rd (Tree.instsKids fs lp H I0 j ps ks) I
  | [], _, _, _, _, _, _, I, hI, _ => by rw [instsKids_nil] at hI; cases hI
  | _ :: _, _, _, _, _, [], _, I, hI, _ => by rw [instsKids_nil_left] at hI; cases hI
  | k :: ks, σ, c :: cs, I0, j, p :: ps, ⟨hkn, hc, hks⟩, I, hI, hn => by
      rw [instsKids_cons, List.mem_append] at hI
      rcases hI with hI | hI
      · by_cases ht : c.taken = true
        · rw [ite_eq_left ht] at hc
          rcases insts_parent k p _ hc I hI hn with h | h
          · exact Or.inl ⟨c, List.mem_cons_self, ht, by rw [h]; exact hkn, by rw [h]; exact hc⟩
          · exact Or.inr (h.mono fun J hJ ↦ by rw [instsKids_cons]; exact List.mem_append_left _ hJ)
        · rw [ite_eq_right ht] at hc
          obtain ⟨⟨f, σ', rfl⟩, -⟩ := hc
          rw [insts_phantom, List.mem_singleton] at hI
          obtain ⟨f', σ'', b, kk, he⟩ := hn
          rw [hI] at he
          cases he
      · rcases instsKids_parent ks σ cs I0 (j + 1) ps hks I hI hn with ⟨c', hc', h⟩ | h
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', h⟩
        · exact Or.inr (h.mono fun J hJ ↦ by rw [instsKids_cons]; exact List.mem_append_right _ hJ)
  | _ :: _, _, [], _, _, _ :: _, h, _, _, _ => h.elim
end

end Parent

end

end LeanVM.Guest.Functions.Sig.PlacedZero

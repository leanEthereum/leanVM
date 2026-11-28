/-
  LeanVM.Guest.Image.Rec

  A position's record in the core IR's image: its fields, what they say of a statement, and the
  kernel's check that they say it.
-/

module

public import LeanVM.Guest.Local.Fold
public import LeanVM.Guest.Renumber
public import LeanVM.Guest.Check

/-!
# Records

The core IR's image (`LeanVM.Guest.Image`) holds a **record** per global position: a number whose
bit fields are what a check reads there. From the low bits:

* `pos` (20 bits): the record's own global position;
* `kind` (5 bits): `kindOf` the statement, `kParams` for a function's parameters, `kEnd` for the
  image's end;
* `ctx` (3 × 20 bits): the context's `e`, `t`, `a` (`Local.AtL`);
* `nv` (12 bits): the number of the statement's own values (`own`);
* `val m` (20 bits each): own value `m`, `V.n (val m)`;
* after the values (`aux`): a constant's limbs (64 and 64 bits), a load's offset (32), a `KECCAK`'s
  number of inputs (12) and parities (1 and 1), a hint's kind (4, `hintKind`), a call's or
  `dispatch`'s number of arguments (12), an `ite`'s zero arm's end and its own end (20 and 20), a
  `match`'s number of arms (12) and each arm's end (20 each), the ends counted from the record's
  position (`Local/Pos`'s pre-order: the zero arm from `1`, the nonzero arm from the zero arm's end, a
  `match`'s arms in order from `1`).

The layout is the checkers' interface: a field never moves, and a new field goes after its kind's last,
so a check reading the fields it knows reads them unchanged.

The position comes first because the kernel hashes a number by its low 64 bits: records alike in
their low bits would share a hash, and the kernel's caches, keyed by terms, would degrade to linear
scans.

`RecOf r g s c`: record `r` is the record at position `g` of statement `s` in context `c`;
`ParamsOf r g f` and `EndOf r g` the same of a function's parameters and the image's end. `recOk`,
`paramsOk` and `endOk` check them field by field (`recOk_spec`, `paramsOk_spec`, `endOk_spec`),
each field compared with its value in the core IR, with recursors and `Nat` operations only, so
that the kernel reduces a field in a few steps; a field's width bounds it, so a comparison also
checks that the value fits.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Core LeanVM.Guest.Local LeanVM.Guest.Check

@[expose] public section

/-! ## Kinds and own values -/

/-- The kind of the image's end record. -/
def kEnd : ℕ := 0

/-- The kind of a function's parameters' record. -/
def kParams : ℕ := 20

/-- An atom's kind: its constructor's index plus one. -/
def atomKind : Atom → ℕ
  | .const .. => 1
  | .add .. => 2
  | .mul .. => 3
  | .copy .. => 4
  | .load .. => 5
  | .assertEq .. => 6
  | .assertNe .. => 7
  | .rangeCheck .. => 8
  | .assertInK .. => 9
  | .keccak .. => 10
  | .frameAddr .. => 11
  | .hint _ => 12
  | .touch .. => 13

/-- A statement's kind: an atom's (`1` to `13`), then `ite`, `match`, `call`, `callIf`, `dispatch`
and `ret` (`14` to `19`). -/
def kindOf : Stmt → ℕ
  | .atom a => atomKind a
  | .ite .. => 14
  | .match_ .. => 15
  | .call .. => 16
  | .callIf .. => 17
  | .dispatch .. => 18
  | .ret _ => 19

/-- A hint's kind: its constructor's index. -/
def hintKind : Hint → ℕ
  | .witness .. => 0
  | .bits .. => 1
  | .bitsExp .. => 2
  | .digitsExp .. => 3
  | .windowsExp .. => 4
  | .limbs .. => 5
  | .log2Ceil .. => 6
  | .inverse .. => 7
  | .alloc .. => 8
  | .allocDyn .. => 9

/-- The values a statement names at its own position (`Stmt.vals` without its blocks'). -/
def own : Stmt → List V
  | .atom a => a.vals
  | .ite c _ _ => [c]
  | .match_ x _ => [x]
  | .call _ args rets => args ++ rets
  | .callIf c _ args => c :: args
  | .dispatch x _ args rets => x :: (args ++ rets)
  | .ret vs => vs

/-! ## Fields -/

/-- Bits `[o, o + w)` of `x`, by an intermediate that keeps `x`'s low bits (the kernel hashes a number by
its low 64 bits, and `x >>> o` would share them across records). -/
def bits (x o w : ℕ) : ℕ := Nat.div (Nat.mod x (Nat.pow 2 (Nat.add o w))) (Nat.pow 2 o)

namespace Rec

/-- The record's position. -/
def pos (r : ℕ) : ℕ := bits r 0 20

/-- The record's kind. -/
def kind (r : ℕ) : ℕ := bits r 20 5

/-- The record's context. -/
def ctx (r : ℕ) : Ctx := ⟨bits r 25 20, bits r 45 20, bits r 65 20⟩

/-- The record's number of own values. -/
def nv (r : ℕ) : ℕ := bits r 85 12

/-- Own value `m`'s number. -/
def val (r m : ℕ) : ℕ := bits r (Nat.add 97 (Nat.mul 20 m)) 20

/-- The own values. -/
def vals (r : ℕ) : List V := (List.range (nv r)).map fun m ↦ V.n (val r m)

/-- Bits `[o, o + w)` after the own values. -/
def aux (r o w : ℕ) : ℕ := bits r (Nat.add (Nat.add 97 (Nat.mul 20 (nv r))) o) w

/-- A constant's low limb. -/
def lo (r : ℕ) : ℕ := aux r 0 64

/-- A constant's high limb. -/
def hi (r : ℕ) : ℕ := aux r 64 64

/-- A load's offset. -/
def off (r : ℕ) : ℕ := aux r 0 32

/-- A `KECCAK`'s number of inputs. -/
def nIns (r : ℕ) : ℕ := aux r 0 12

/-- A `KECCAK`'s input parity. -/
def inOdd (r : ℕ) : ℕ := aux r 12 1

/-- A `KECCAK`'s output parity. -/
def outOdd (r : ℕ) : ℕ := aux r 13 1

/-- A hint's kind. -/
def hint (r : ℕ) : ℕ := aux r 0 4

/-- A call's or `dispatch`'s number of arguments. -/
def nArgs (r : ℕ) : ℕ := aux r 0 12

/-- An `ite`'s zero arm's end, from its position. -/
def zEnd (r : ℕ) : ℕ := aux r 0 20

/-- An `ite`'s end, from its position. -/
def iteEnd (r : ℕ) : ℕ := aux r 20 20

/-- A `match`'s number of arms. -/
def nArms (r : ℕ) : ℕ := aux r 0 12

/-- A `match`'s arm `k`'s end, from its position. -/
def armEnd (r k : ℕ) : ℕ := aux r (Nat.add 12 (Nat.mul 20 k)) 20

end Rec

/-! ## What a record says -/

/-- What a record holds after its values, by the statement's kind. -/
def AuxOf (r : ℕ) : Stmt → Prop
  | .atom (.const _ x) => Rec.lo r = limbNat x 0 ∧ Rec.hi r = limbNat x 1
  | .atom (.load _ _ o) => Rec.off r = o
  | .atom (.keccak ins _ io oo) => Rec.nIns r = ins.length ∧ Rec.inOdd r = io.toNat ∧ Rec.outOdd r = oo.toNat
  | .atom (.hint h) => Rec.hint r = hintKind h
  | .call _ args _ => Rec.nArgs r = args.length
  | .dispatch _ _ args _ => Rec.nArgs r = args.length
  | .ite _ z n => Rec.zEnd r = 1 + sizeL z ∧ Rec.iteEnd r = 1 + sizeL z + sizeL n
  | .match_ _ arms => Rec.nArms r = arms.length ∧ ∀ k < arms.length, Rec.armEnd r k = 1 + sizeA (arms.take (k + 1))
  | _ => True

/-- **Record `r` is the record at position `g` of statement `s` in context `c`.** -/
structure RecOf (r g : ℕ) (s : Stmt) (c : Ctx) : Prop where
  pos : Rec.pos r = g
  kind : Rec.kind r = kindOf s
  ctx : Rec.ctx r = c
  vals : Rec.vals r = own s
  aux : AuxOf r s

/-- **Record `r` is the parameters' record at position `g` of a function of parameters `ps` and
end `e`**: kind `kParams`, context `⟨e, 0, 0⟩`. -/
structure ParamsOf (r g : ℕ) (ps : List V) (e : ℕ) : Prop where
  pos : Rec.pos r = g
  kind : Rec.kind r = kParams
  ctx : Rec.ctx r = ⟨e, 0, 0⟩
  vals : Rec.vals r = ps

/-- **Record `r` is the end record at position `g`.** -/
structure EndOf (r g : ℕ) : Prop where
  pos : Rec.pos r = g
  kind : Rec.kind r = kEnd

/-! ## The checks -/

/-- Value `v` is `V.n` of the 20 bits of `r` from `o`. -/
noncomputable def vOk (r o : ℕ) (v : V) : Bool :=
  V.casesOn (motive := fun _ ↦ Bool) v fun path tag idx ↦
    List.casesOn (motive := fun _ ↦ Bool) path (Nat.beq tag 0 && Nat.beq (bits r o 20) idx) fun _ _ ↦ false

/-- The values `vs` are own values `m`, `m + 1`, …, then `k` of the next index. -/
noncomputable def valsK (r : ℕ) (vs : List V) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ ↦ ℕ → (ℕ → Bool) → Bool) (fun m k ↦ k m)
    (fun v _ rest m k ↦ vOk r (Nat.add 97 (Nat.mul 20 m)) v && rest (Nat.succ m) k) vs

/-- The record has `m` own values. -/
noncomputable def nvIs (r m : ℕ) : Bool := Nat.beq (Rec.nv r) m

/-- The own values are `vs`. -/
noncomputable def valsOk (r : ℕ) (vs : List V) : Bool := valsK r vs 0 (nvIs r)

/-- A hint's destination's values, then `k`. -/
noncomputable def destK (r : ℕ) (d : Dest) (m : ℕ) (k : ℕ → Bool) : Bool :=
  Dest.casesOn (motive := fun _ ↦ Bool) d (fun cs ↦ valsK r cs m k) (fun p _ _ ↦ valsK r [p] m k)

/-- The own values are a hint's (`Hint.vals`), and its kind follows them. -/
noncomputable def hintOk (r : ℕ) (h : Hint) : Bool :=
  Nat.beq (Rec.hint r) (hintKind h) &&
  Hint.casesOn (motive := fun _ ↦ Bool) h
    (fun _ d ↦ destK r d 0 (nvIs r))
    (fun v _ _ d ↦ valsK r [v] 0 fun m ↦ destK r d m (nvIs r))
    (fun v _ d ↦ valsK r [v] 0 fun m ↦ destK r d m (nvIs r))
    (fun v _ _ _ _ sc d ↦ valsK r (v :: sc.toList) 0 fun m ↦ destK r d m (nvIs r))
    (fun v _ _ _ d ↦ valsK r [v] 0 fun m ↦ destK r d m (nvIs r))
    (fun v d ↦ valsOk r (v :: d))
    (fun b _ _ dst ↦ destK r b 0 fun m ↦ valsK r [dst] m (nvIs r))
    (fun x d ↦ valsOk r [x, d])
    (fun d _ ↦ valsOk r [d])
    (fun d s ↦ valsOk r [d, s])

/-- The position, kind and context. -/
noncomputable def hdrOk (r g k : ℕ) (c : Ctx) : Bool :=
  Nat.beq (Rec.pos r) g && Nat.beq (Rec.kind r) k && Nat.beq (bits r 25 20) c.e && Nat.beq (bits r 45 20) c.t &&
    Nat.beq (bits r 65 20) c.a

/-- An atom's own values and what follows them. -/
noncomputable def atomOk (r : ℕ) (a : Atom) : Bool :=
  Atom.casesOn (motive := fun _ ↦ Bool) a
    (fun d x ↦ valsOk r [d] && Nat.beq (Rec.lo r) (limbNat x 0) && Nat.beq (Rec.hi r) (limbNat x 1))
    (fun d a b ↦ valsOk r [d, a, b])
    (fun d a b ↦ valsOk r [d, a, b])
    (fun d s ↦ valsOk r [d, s])
    (fun d p o ↦ valsOk r [d, p] && Nat.beq (Rec.off r) o)
    (fun a b ↦ valsOk r [a, b])
    (fun x i p ↦ valsOk r [x, i, p])
    (fun x y t1 t2 k ↦ valsOk r [x, y, t1, t2, k])
    (fun a b ↦ valsOk r [a, b])
    (fun ins outs io oo ↦ valsK r ins 0 (fun m ↦ Nat.beq (Rec.nIns r) m && valsK r outs m (nvIs r)) &&
      Nat.beq (Rec.inOdd r) io.toNat && Nat.beq (Rec.outOdd r) oo.toNat)
    (fun p run ↦ valsOk r (p :: run))
    (fun h ↦ hintOk r h)
    (fun t p ↦ valsOk r [t, p])

/-- The arms' ends from arm `k`, the arms before it ending at `e`, then the number of arms. -/
noncomputable def armsOk (r : ℕ) (arms : List (List Stmt)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun k _ ↦ Nat.beq (Rec.nArms r) k)
    (fun b _ rest k e ↦ Nat.beq (Rec.armEnd r k) (Nat.add e (sizeL b)) && rest (Nat.succ k) (Nat.add e (sizeL b))) arms

/-- **The check of `RecOf r g s c`.** -/
noncomputable def recOk (r g : ℕ) (s : Stmt) (c : Ctx) : Bool :=
  hdrOk r g (kindOf s) c &&
  Stmt.rec (motive_1 := fun _ ↦ Bool) (motive_2 := fun _ ↦ Bool) (motive_3 := fun _ ↦ Bool)
    (fun a ↦ atomOk r a)
    (fun x z n _ _ ↦ valsOk r [x] && Nat.beq (Rec.zEnd r) (Nat.add 1 (sizeL z)) &&
      Nat.beq (Rec.iteEnd r) (Nat.add (Nat.add 1 (sizeL z)) (sizeL n)))
    (fun x arms _ ↦ valsOk r [x] && armsOk r arms 0 1)
    (fun _ args rets ↦ valsK r args 0 (fun m ↦ Nat.beq (Rec.nArgs r) m && valsK r rets m (nvIs r)))
    (fun x _ args ↦ valsOk r (x :: args))
    (fun x _ args rets ↦ valsK r (x :: args) 0 (fun m ↦ Nat.beq (Rec.nArgs r) (Nat.pred m) &&
      valsK r rets m (nvIs r)))
    (fun vs ↦ valsOk r vs)
    true (fun _ _ _ _ ↦ true) true (fun _ _ _ _ ↦ true) s

/-- **The check of `ParamsOf r g ps e`**, `e` the record's own. -/
noncomputable def paramsOk (r g : ℕ) (ps : List V) : Bool :=
  Nat.beq (Rec.pos r) g && Nat.beq (Rec.kind r) kParams && Nat.beq (bits r 45 20) 0 && Nat.beq (bits r 65 20) 0 &&
    valsOk r ps

/-- **The check of `EndOf r g`.** -/
noncomputable def endOk (r g : ℕ) : Bool := Nat.beq (Rec.pos r) g && Nat.beq (Rec.kind r) kEnd

/-! ## What the checks show -/

/-- Values `vs` are own values `m`, `m + 1`, …. -/
def ValsAt (r m : ℕ) (vs : List V) : Prop := ∀ i (h : i < vs.length), vs[i] = V.n (Rec.val r (m + i))

theorem vOk_spec {r o : ℕ} {v : V} (h : vOk r o v = true) : v = V.n (bits r o 20) := by
  obtain ⟨path, tag, idx⟩ := v
  cases path with
  | cons => cases h
  | nil =>
    change (Nat.beq tag 0 && Nat.beq (bits r o 20) idx) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, h.2]

theorem valsK_spec {r : ℕ} {k : ℕ → Bool} : ∀ (vs : List V) (m : ℕ), valsK r vs m k = true →
    ValsAt r m vs ∧ k (m + vs.length) = true
  | [], m, h => ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), h⟩
  | v :: vs, m, h => by
    change (vOk r (Nat.add 97 (Nat.mul 20 m)) v && valsK r vs (Nat.succ m) k) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hv, hrest⟩ := valsK_spec vs (m + 1) h.2
    refine ⟨fun i hi ↦ ?_, by rw [List.length_cons, show m + (vs.length + 1) = m + 1 + vs.length by omega]; exact hrest⟩
    cases i with
    | zero => rw [List.getElem_cons_zero, vOk_spec h.1, Nat.add_zero]; rfl
    | succ i =>
      rw [List.getElem_cons_succ, hv i (by simpa using hi)]
      rw [show m + 1 + i = m + (i + 1) by omega]

theorem ValsAt.append {r m : ℕ} {vs ws : List V} (h1 : ValsAt r m vs) (h2 : ValsAt r (m + vs.length) ws) :
    ValsAt r m (vs ++ ws) := by
  intro i hi
  by_cases h : i < vs.length
  · rw [List.getElem_append_left h]; exact h1 i h
  · rw [List.getElem_append_right (by omega), h2 _ (by simp at hi; omega)]
    rw [show m + vs.length + (i - vs.length) = m + i by omega]

theorem vals_eq {r : ℕ} {vs : List V} (h : ValsAt r 0 vs) (hn : Rec.nv r = vs.length) : Rec.vals r = vs := by
  apply List.ext_getElem
  · simp [Rec.vals, hn]
  · intro i h1 h2
    simp only [Rec.vals, List.getElem_map, List.getElem_range]
    rw [h i h2, Nat.zero_add]

theorem nvIs_spec {r m : ℕ} (h : nvIs r m = true) : Rec.nv r = m := Nat.eq_of_beq_eq_true h

theorem valsOk_spec {r : ℕ} {vs : List V} (h : valsOk r vs = true) : Rec.vals r = vs := by
  obtain ⟨h1, h2⟩ := valsK_spec vs 0 h
  exact vals_eq h1 (by rw [nvIs_spec h2, Nat.zero_add])

/-- Values `vs` then `ws` from own value `0`, ending the record's values. -/
theorem valsK_append {r : ℕ} {vs ws : List V} {k : ℕ → Bool}
    (h : valsK r vs 0 (fun m ↦ k m && valsK r ws m (nvIs r)) = true) : Rec.vals r = vs ++ ws ∧ k vs.length = true := by
  obtain ⟨h1, h2⟩ := valsK_spec vs 0 h
  rw [Bool.and_eq_true, Nat.zero_add] at h2
  obtain ⟨h3, h4⟩ := valsK_spec ws _ h2.2
  exact ⟨vals_eq (h1.append (by rwa [Nat.zero_add])) (by rw [nvIs_spec h4, List.length_append]), h2.1⟩

theorem destK_spec {r m : ℕ} {d : Dest} {k : ℕ → Bool} (h : destK r d m k = true) :
    ValsAt r m d.vals ∧ k (m + d.vals.length) = true := by
  cases d with
  | stack cs => exact valsK_spec cs m h
  | heap p _ _ => exact valsK_spec [p] m h

/-- Values `vs` then a destination's, ending the record's values. -/
theorem valsK_dest {r : ℕ} {vs : List V} {d : Dest}
    (h : valsK r vs 0 (fun m ↦ destK r d m (nvIs r)) = true) : Rec.vals r = vs ++ d.vals := by
  obtain ⟨h1, h2⟩ := valsK_spec vs 0 h
  obtain ⟨h3, h4⟩ := destK_spec h2
  rw [Nat.zero_add] at h3 h4
  exact vals_eq (h1.append (by rwa [Nat.zero_add])) (by rw [nvIs_spec h4, List.length_append])

theorem hintOk_spec {r : ℕ} {h : Hint} (H : hintOk r h = true) : Rec.vals r = h.vals ∧ Rec.hint r = hintKind h := by
  unfold hintOk at H
  rw [Bool.and_eq_true] at H
  refine ⟨?_, Nat.eq_of_beq_eq_true H.1⟩
  have H := H.2
  cases h with
  | witness _ d =>
    obtain ⟨h1, h2⟩ := destK_spec H
    exact vals_eq h1 (by rw [nvIs_spec h2, Nat.zero_add]; rfl)
  | bits v _ _ d => exact valsK_dest H
  | bitsExp v _ d => exact valsK_dest H
  | digitsExp v _ _ _ _ sc d =>
    rw [valsK_dest H]; cases sc <;> rfl
  | windowsExp v _ _ _ d => exact valsK_dest H
  | limbs v d => exact valsOk_spec H
  | log2Ceil b _ _ dst =>
    obtain ⟨h1, h2⟩ := destK_spec H
    obtain ⟨h3, h4⟩ := valsK_spec [dst] _ h2
    exact vals_eq (h1.append h3) (by rw [nvIs_spec h4]; simp [Hint.vals])
  | inverse x d => exact valsOk_spec H
  | alloc d _ => exact valsOk_spec H
  | allocDyn d s => exact valsOk_spec H

theorem hdrOk_spec {r g k : ℕ} {c : Ctx} (h : hdrOk r g k c = true) :
    Rec.pos r = g ∧ Rec.kind r = k ∧ Rec.ctx r = c := by
  simp only [hdrOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, by rw [Rec.ctx, h3, h4, h5]⟩

theorem atomOk_spec {r : ℕ} {a : Atom} (h : atomOk r a = true) : Rec.vals r = a.vals ∧ AuxOf r (.atom a) := by
  cases a with
  | const d x =>
    change (valsOk r [d] && Nat.beq (Rec.lo r) (limbNat x 0) && Nat.beq (Rec.hi r) (limbNat x 1)) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨valsOk_spec h.1.1, h.1.2, h.2⟩
  | load d p o =>
    change (valsOk r [d, p] && Nat.beq (Rec.off r) o) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨valsOk_spec h.1, h.2⟩
  | keccak ins outs io oo =>
    change (valsK r ins 0 (fun m ↦ Nat.beq (Rec.nIns r) m && valsK r outs m (nvIs r)) &&
      Nat.beq (Rec.inOdd r) io.toNat && Nat.beq (Rec.outOdd r) oo.toNat) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2⟩ := valsK_append h.1.1
    exact ⟨h1, Nat.eq_of_beq_eq_true h2, h.1.2, h.2⟩
  | hint hh =>
    obtain ⟨h1, h2⟩ := hintOk_spec h
    exact ⟨h1, h2⟩
  | add d a b => exact ⟨valsOk_spec h, trivial⟩
  | mul d a b => exact ⟨valsOk_spec h, trivial⟩
  | copy d s => exact ⟨valsOk_spec h, trivial⟩
  | assertEq a b => exact ⟨valsOk_spec h, trivial⟩
  | assertNe x i p => exact ⟨valsOk_spec h, trivial⟩
  | rangeCheck x y t1 t2 k => exact ⟨valsOk_spec h, trivial⟩
  | assertInK a b => exact ⟨valsOk_spec h, trivial⟩
  | frameAddr p run => exact ⟨valsOk_spec h, trivial⟩
  | touch t p => exact ⟨valsOk_spec h, trivial⟩

theorem armsOk_spec {r : ℕ} : ∀ (arms : List (List Stmt)) (k e : ℕ), armsOk r arms k e = true →
    (∀ i < arms.length, Rec.armEnd r (k + i) = e + sizeA (arms.take (i + 1))) ∧ Rec.nArms r = k + arms.length
  | [], k, _, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simpa using Nat.eq_of_beq_eq_true h⟩
  | b :: bs, k, e, h => by
    change (Nat.beq (Rec.armEnd r k) (Nat.add e (sizeL b)) && armsOk r bs (Nat.succ k) (Nat.add e (sizeL b))) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨ih1, ih2⟩ := armsOk_spec bs _ _ h.2
    refine ⟨fun i hi ↦ ?_, by rw [ih2, List.length_cons]; omega⟩
    cases i with
    | zero => simp [Nat.eq_of_beq_eq_true h.1, sizeA]
    | succ i =>
      rw [show k + (i + 1) = Nat.succ k + i by omega, ih1 i (by simpa using hi), List.take_succ_cons, sizeA]
      show Nat.add e (sizeL b) + _ = _
      simp only [Nat.add_eq]; omega

/-- **What `recOk` checks.** -/
theorem recOk_spec {r g : ℕ} {s : Stmt} {c : Ctx} (h : recOk r g s c = true) : RecOf r g s c := by
  unfold recOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := hdrOk_spec h.1
  have h := h.2
  cases s with
  | atom a => exact ⟨h1, h2, h3, (atomOk_spec h).1, (atomOk_spec h).2⟩
  | ite x z n =>
    change (valsOk r [x] && Nat.beq (Rec.zEnd r) (Nat.add 1 (sizeL z)) &&
      Nat.beq (Rec.iteEnd r) (Nat.add (Nat.add 1 (sizeL z)) (sizeL n))) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨h1, h2, h3, valsOk_spec h.1.1, h.1.2, h.2⟩
  | match_ x arms =>
    change (valsOk r [x] && armsOk r arms 0 1) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨e1, e2⟩ := armsOk_spec arms 0 1 h.2
    exact ⟨h1, h2, h3, valsOk_spec h.1, by rw [e2, Nat.zero_add], fun k hk ↦ by rw [← e1 k hk, Nat.zero_add]⟩
  | call _ args rets => exact ⟨h1, h2, h3, (valsK_append h).1, Nat.eq_of_beq_eq_true (valsK_append h).2⟩
  | callIf x _ args => exact ⟨h1, h2, h3, valsOk_spec h, trivial⟩
  | dispatch x _ args rets =>
    obtain ⟨hv, hn⟩ := valsK_append (vs := x :: args) h
    exact ⟨h1, h2, h3, hv, show Rec.nArgs r = args.length by simpa using Nat.eq_of_beq_eq_true hn⟩
  | ret vs => exact ⟨h1, h2, h3, valsOk_spec h, trivial⟩

/-- **What `paramsOk` checks**, the end the record's own. -/
theorem paramsOk_spec {r g : ℕ} {ps : List V} (h : paramsOk r g ps = true) : ParamsOf r g ps (Rec.ctx r).e := by
  simp only [paramsOk, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, by simp only [Rec.ctx, h3, h4], valsOk_spec h5⟩

/-- **What `endOk` checks.** -/
theorem endOk_spec {r g : ℕ} (h : endOk r g = true) : EndOf r g := by
  simp only [endOk, Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨h.1, h.2⟩

end
end LeanVM.Guest.Image

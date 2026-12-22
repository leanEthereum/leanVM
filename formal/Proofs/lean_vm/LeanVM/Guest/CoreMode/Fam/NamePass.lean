/-
  LeanVM.Guest.CoreMode.Fam.NamePass

  One pass over a body for its stores of named values (`Compiler.storesNamedB`) and its back-solved
  products' other factors (`Res.mulNzB`), the named values kept as ranges of indices.
-/

module

public import LeanVM.Guest.CoreMode.Fam.MulNz
public import LeanVM.Core.Renumber
public import LeanVM.Compiler.Kernel.Seq

/-!
# The named values of a body, as ranges

`Compiler.storesNamedB` and `Res.mulNzB` each walk a body with a map of the values named so far. The core numbers a
body's values in the order they appear, so those a block has named are a few ranges of indices, and `namePassB` checks
both in one walk whose state (`NSt`) is those ranges: a value that appears next extends the last one, and a lookup
compares a few numbers. After a `match` or an `ite`, only what every arm names is named: a value past the branch's
first index is one arm's own, and one before it counts if it lies in the window `[w0, w1)`, whose named values are
also the bits of a number, the arms' numbers intersected. `ks` lists the values whose being nonzero is kept.

The window and `ks` are hints: `namePassB_stores` and `namePassB_mulNz` hold for any. So is the numbering: a value out
of order, or an operand of a `KECCAK` before its first other use, is left out, and the pass can only refuse more.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler

@[expose] public section

/-! ## The state -/

/-- **The named values**: the indices of `[lo, hi)`, of the ranges `L`, and of the window's bits `X`; the listed values
known nonzero, `K`. -/
inductive NSt where
  | mk (lo hi : ℕ) (L : List (ℕ × ℕ)) (X : ℕ) (K : List ℕ)

/-- `k i` for a value `V.n i`, `d` for another. -/
def onN {α : Type} (v : V) (d : α) (k : ℕ → α) : α :=
  V.casesOn (motive := fun _ ↦ α) v fun p t i ↦
    List.casesOn (motive := fun _ ↦ α) p (Nat.rec (motive := fun _ ↦ α) (k i) (fun _ _ ↦ d) t) fun _ _ ↦ d

/-- Whether index `i` of the window from `w0` is a bit of `X`. -/
def winHas (w0 X i : ℕ) : Bool :=
  Bool.rec false (Nat.beq (Nat.land (Nat.shiftRight X (Nat.sub i w0)) 1) 1) (Nat.ble w0 i)

/-- Whether a range of `L`, in decreasing order, has `i`; `d` past them. -/
def segHas (d : Bool) (i : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) d (fun r _ ih ↦ Prod.casesOn (motive := fun _ ↦ Bool) r fun lo hi ↦
    Bool.rec ih (Bool.rec d true (Nat.ble (Nat.succ i) hi)) (Nat.ble lo i)) L

/-- Whether the value `V.n i` is named. -/
def NSt.hasI (w0 : ℕ) (S : NSt) (i : ℕ) : Bool :=
  NSt.casesOn (motive := fun _ ↦ Bool) S fun lo hi L X _ ↦ segHas (winHas w0 X i) i ((lo, hi) :: L)

/-- Whether `v` is named. -/
def NSt.has (w0 : ℕ) (S : NSt) (v : V) : Bool := onN v false (S.hasI w0)

/-- The window's bits `X` with `i`, if in the window. -/
def winAdd (w0 w1 X i : ℕ) : ℕ :=
  Bool.rec (Bool.rec X (Nat.lor X (Nat.shiftLeft 1 (Nat.sub i w0))) (Nat.ble w0 i)) X (Nat.ble w1 i)

/-- The state with `V.n i` named. -/
def NSt.addI (w0 w1 : ℕ) (S : NSt) (i : ℕ) : NSt :=
  NSt.casesOn (motive := fun _ ↦ NSt) S fun lo hi L X K ↦
    natSeqK (winAdd w0 w1 X i) fun X' ↦
      Bool.rec (Bool.rec (.mk i (Nat.succ i) ((lo, hi) :: L) X' K) (.mk lo (Nat.succ i) L X' K) (Nat.beq i hi))
        (.mk lo hi L X' K) (Nat.ble (Nat.succ i) hi)

/-- The state with the values `vs` named, one not a `V.n i` left out. -/
def NSt.addL (w0 w1 : ℕ) (vs : List V) : NSt → NSt :=
  List.rec (motive := fun _ ↦ NSt → NSt) (fun S ↦ S)
    (fun v _ ih S ↦ NSt.casesOn (motive := fun _ ↦ NSt) (onN v S (S.addI w0 w1)) fun lo hi L X K ↦
      ih (.mk lo hi L X K)) vs

/-- Whether bit `i` of `ks` is set: whether the value `V.n i`'s being nonzero is kept. -/
def bitAt (ks i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight ks i) 1) 1

/-- Whether `v` is known nonzero: listed, so that most lookups do not walk `K`. -/
def kHas (ks : ℕ) (K : List ℕ) (v : V) : Bool := onN v false fun i ↦ Bool.rec false (K.any (Nat.beq i)) (bitAt ks i)

/-- `K` with `v`, if listed. -/
def kAdd (ks : ℕ) (v : V) (K : List ℕ) : List ℕ := onN v K fun i ↦ Bool.rec K (i :: K) (bitAt ks i)

/-- The state with the nonzero values `K`. -/
def NSt.setK (S : NSt) (K : List ℕ) : NSt :=
  NSt.casesOn (motive := fun _ ↦ NSt) S fun lo hi L X _ ↦ .mk lo hi L X K

/-- The nonzero values. -/
def NSt.k (S : NSt) : List ℕ := NSt.casesOn (motive := fun _ ↦ List ℕ) S fun _ _ _ _ K ↦ K

/-! ## The walk -/

/-- The nonzero values after a constant (`mulNzAtom`). -/
def kConst (ks : ℕ) (d : V) (c : E) (K : List ℕ) : List ℕ :=
  Bool.rec K (Bool.rec K (kAdd ks d K) (cnz c)) (onN d false (bitAt ks))

/-- The nonzero values after a product (`mulNzAtom`). -/
def kMul (ks : ℕ) (d a b : V) (K : List ℕ) : List ℕ :=
  List.casesOn (motive := fun _ ↦ List ℕ) K [] fun _ _ ↦
    Bool.rec (Bool.rec K (kAdd ks d K) (kHas ks K a && kHas ks K b)) (kAdd ks b (kAdd ks a K)) (kHas ks K d)

/-- **An atom's step**: the state after it, if its check holds (`storeOk`, `mulOk`). -/
def nmAtom (isRead : V → V → ℕ → Bool) (w0 w1 : ℕ) (ks : ℕ) (S : NSt) : Atom → Option NSt
  | .const d c => some ((S.addL w0 w1 [d]).setK (kConst ks d c S.k))
  | .mul d a b =>
    Bool.rec none (some ((S.addL w0 w1 [d, a, b]).setK (kMul ks d a b S.k)))
      ((S.has w0 a || (kHas ks S.k b || kHas ks S.k d)) && (S.has w0 b || (kHas ks S.k a || kHas ks S.k d)))
  | .load d p off => Bool.rec none (some (S.addL w0 w1 [d, p])) (S.has w0 d || isRead d p off)
  | .keccak _ outs _ => some (S.addL w0 w1 outs)
  | a => some (S.addL w0 w1 (atomNames a))

/-- The state an arm starts from: the ranges before it, and an empty one from `t`. -/
def armSt (S : NSt) (t : ℕ) : NSt :=
  NSt.casesOn (motive := fun _ ↦ NSt) S fun lo hi L X K ↦ .mk t t ((lo, hi) :: L) X K

/-- The state after a branch from `S`: its first index past the arms' values, the arms' common bits. -/
def joinSt (S : NSt) (t : ℕ) (m : Option ℕ) : NSt :=
  NSt.casesOn (motive := fun _ ↦ NSt) S fun lo hi L X K ↦
    natSeqK (Option.rec X (fun m ↦ m) m) fun X' ↦ .mk t t ((lo, hi) :: L) X' K

/-- The first index past the named values. -/
def NSt.top (S : NSt) : ℕ := NSt.casesOn (motive := fun _ ↦ ℕ) S fun _ hi _ _ _ ↦ hi

/-- The arms' common bits with one more arm's, its state after it `S`. -/
def meetX (m : Option ℕ) (S : NSt) : ℕ :=
  NSt.casesOn (motive := fun _ ↦ ℕ) S fun _ _ _ X _ ↦ Option.rec X (fun m ↦ Nat.land m X) m

/-- `f` of a state, evaluated first, if there is one. -/
def bindSt {α : Type} (o : Option NSt) (f : NSt → Option α) : Option α :=
  Option.rec (motive := fun _ ↦ Option α) none (fun S ↦ f S) o

/-- What a branch's arms give: past the last one's values, their common bits. -/
def bindArms (o : Option (ℕ × Option ℕ)) (f : ℕ → Option ℕ → Option NSt) : Option NSt :=
  Option.rec (motive := fun _ ↦ Option NSt) none
    (fun r ↦ Prod.casesOn (motive := fun _ ↦ Option NSt) r fun t m ↦ f t m) o

section Walk

variable (isRead : V → V → ℕ → Bool) (w0 w1 : ℕ) (ks : ℕ)

/-- One more arm `g` from the branch's state `S`. -/
def armStep (S : NSt) (g : NSt → Option NSt) (next : ℕ → Option ℕ → Option (ℕ × Option ℕ)) (t : ℕ) (m : Option ℕ) :
    Option (ℕ × Option ℕ) :=
  bindSt (g (armSt S t)) fun S' ↦ natSeqK (meetX m S') fun m' ↦ natSeqK S'.top fun t' ↦ next t' (some m')

/-- `Stmt`'s recursor `r` (`Stmt.rec`, `rec_1` or `rec_2`) with the walk's minor premises. -/
local macro "nm_rec% " r:ident : term =>
  `($r (motive_1 := fun _ ↦ NSt → Option NSt) (motive_2 := fun _ ↦ NSt → Option NSt)
    (motive_3 := fun _ ↦ NSt → ℕ → Option ℕ → Option (ℕ × Option ℕ))
    (fun a S ↦ nmAtom isRead w0 w1 ks S a)
    (fun c _ _ z n S ↦ bindSt (some (S.addL w0 w1 [c])) fun S ↦
      bindArms (armStep S z (armStep S n fun t m ↦ some (t, m)) S.top none) fun t m ↦ some (joinSt S t m))
    (fun _ _ as S ↦ bindArms (as S S.top none) fun t m ↦ some (joinSt S t m))
    (fun _ args rets S ↦ some (S.addL w0 w1 (args ++ rets)))
    (fun c _ args S ↦ some (S.addL w0 w1 (c :: args)))
    (fun _ _ args rets S ↦ some (S.addL w0 w1 (args ++ rets)))
    (fun _ S ↦ some S)
    (fun S ↦ some S) (fun _ _ s ss S ↦ bindSt (s S) ss)
    (fun _ t m ↦ some (t, m)) (fun _ _ a as S ↦ armStep S a (as S)))

/-- **A statement's walk**, by the recursor, for the kernel: the state after it, if its checks hold. -/
noncomputable def nmS : Stmt → NSt → Option NSt := nm_rec% Stmt.rec

/-- A block's walk. -/
noncomputable def nmL : List Stmt → NSt → Option NSt := nm_rec% Stmt.rec_1

/-- The walk of a branch's arms from its state, the first index past the arms before and their common bits. -/
noncomputable def nmA : List (List Stmt) → NSt → ℕ → Option ℕ → Option (ℕ × Option ℕ) := nm_rec% Stmt.rec_2

end Walk

/-- **The check**: `Compiler.storesNamedB isRead fn` (`namePassB_stores`) and `mulNzB nz fn` for any `nz` with the
values `V.n i`, `i ∈ K` (`namePassB_mulNz`), in one walk. The window `[w0, w1)` and the list `ks` are hints. -/
noncomputable def namePassB (isRead : V → V → ℕ → Bool) (w0 w1 : ℕ) (ks K : List ℕ) (fn : Fn) : Bool :=
  natSeqK (ks.foldr (fun i m ↦ Nat.lor (Nat.shiftLeft 1 i) m) 0) fun ks ↦
    (nmL isRead w0 w1 ks fn.body (NSt.addL w0 w1 fn.params (.mk 0 0 [] 0 K))).isSome

/-! ## Soundness -/

section Sound

variable {isRead : V → V → ℕ → Bool} {w0 w1 : ℕ} {ks : ℕ}

theorem onN_cases {α : Type} (v : V) (d : α) (k : ℕ → α) : (∃ i, v = V.n i ∧ onN v d k = k i) ∨ onN v d k = d := by
  obtain ⟨p, t, i⟩ := v
  rcases p with _ | ⟨x, p⟩
  · cases t
    · exact Or.inl ⟨i, rfl, rfl⟩
    · exact Or.inr rfl
  · exact Or.inr rfl

theorem bit_iff (m i : ℕ) : Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1 = m.testBit i := by
  rw [show Nat.land (Nat.shiftRight m i) 1 = (m >>> i) &&& 1 from rfl, Nat.and_one_is_mod,
    Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

theorem winHas_iff {X i : ℕ} : winHas w0 X i = true ↔ w0 ≤ i ∧ X.testBit (i - w0) = true := by
  unfold winHas
  rw [bit_iff]
  cases h : Nat.ble w0 i
  · exact ⟨fun h ↦ (nomatch h), fun h' ↦ by rw [Nat.ble_eq_true_of_le h'.1] at h; cases h⟩
  · exact ⟨fun h' ↦ ⟨Nat.le_of_ble_eq_true h, h'⟩, fun h' ↦ h'.2⟩

theorem winHas_winAdd {X i j : ℕ} (h : winHas w0 (winAdd w0 w1 X i) j = true) : j = i ∨ winHas w0 X j = true := by
  unfold winAdd at h
  cases h1 : Nat.ble w1 i <;> rw [h1] at h
  · cases h0 : Nat.ble w0 i <;> rw [h0] at h
    · exact Or.inr h
    · obtain ⟨hj, hb⟩ := winHas_iff.mp h
      change (X ||| 1 <<< (i - w0)).testBit (j - w0) = true at hb
      have hi := Nat.le_of_ble_eq_true h0
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact Or.inr (winHas_iff.mpr ⟨hj, hb⟩)
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hb
        have := of_decide_eq_true hb
        exact Or.inl (by omega)
  · exact Or.inr h

/-- What a lookup finds: an index of a range, or the default. -/
theorem segHas_iff {d : Bool} {i : ℕ} : ∀ {L : List (ℕ × ℕ)}, segHas d i L = true →
    d = true ∨ ∃ r ∈ L, r.1 ≤ i ∧ i < r.2
  | [], h => Or.inl h
  | (lo, hi) :: L, h => by
    change Bool.rec (segHas d i L) (Bool.rec d true (Nat.ble (Nat.succ i) hi)) (Nat.ble lo i) = true at h
    cases h1 : Nat.ble lo i <;> rw [h1] at h
    · exact (segHas_iff h).imp_right fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · cases h2 : Nat.ble (Nat.succ i) hi <;> rw [h2] at h
      · exact Or.inl h
      · exact Or.inr ⟨_, List.mem_cons_self, Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩

/-- **The state's named values are among `N`**: its ranges' and its window's. -/
def NamedIn (w0 : ℕ) (S : NSt) (N : VMap Unit) : Prop :=
  match S with
  | .mk lo hi L X _ => (∀ r ∈ (lo, hi) :: L, ∀ i, r.1 ≤ i → i < r.2 → N.contains (V.n i) = true) ∧
    ∀ i, winHas w0 X i = true → N.contains (V.n i) = true

theorem NamedIn.has {S : NSt} {N : VMap Unit} (h : NamedIn w0 S N) {v : V} (hv : S.has w0 v = true) :
    N.contains v = true := by
  obtain ⟨lo, hi, L, X, K⟩ := S
  rcases onN_cases v false (NSt.hasI w0 (.mk lo hi L X K)) with ⟨i, rfl, e⟩ | e
  · rw [NSt.has, e] at hv
    rcases segHas_iff (d := winHas w0 X i) (L := (lo, hi) :: L) hv with hv | ⟨r, hr, h1, h2⟩
    · exact h.2 i hv
    · exact h.1 r hr i h1 h2
  · rw [NSt.has, e] at hv
    cases hv

theorem NamedIn.mono {S : NSt} {N N' : VMap Unit} (h : NamedIn w0 S N)
    (hN : ∀ v, N.contains v = true → N'.contains v = true) : NamedIn w0 S N' := by
  obtain ⟨lo, hi, L, X, K⟩ := S
  exact ⟨fun r hr i h1 h2 ↦ hN _ (h.1 r hr i h1 h2), fun i hi ↦ hN _ (h.2 i hi)⟩

theorem NamedIn.addI {S : NSt} {N : VMap Unit} (h : NamedIn w0 S N) {i : ℕ} (hi : N.contains (V.n i) = true) :
    NamedIn w0 (S.addI w0 w1 i) N := by
  obtain ⟨lo, hi', L, X, K⟩ := S
  have hX : ∀ j, winHas w0 (winAdd w0 w1 X i) j = true → N.contains (V.n j) = true := fun j hj ↦ by
    rcases winHas_winAdd hj with rfl | hj
    · exact hi
    · exact h.2 j hj
  simp only [NSt.addI, natSeqK_eq]
  cases h1 : Nat.ble (Nat.succ i) hi'
  · cases h2 : Nat.beq i hi'
    · refine ⟨fun r hr j h3 h4 ↦ ?_, hX⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain rfl : j = i := by change i ≤ j at h3; change j < i + 1 at h4; omega
        exact hi
      · exact h.1 r hr j h3 h4
    · obtain rfl := Nat.eq_of_beq_eq_true h2
      refine ⟨fun r hr j h3 h4 ↦ ?_, hX⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h4 with h4 | rfl
        · exact h.1 _ List.mem_cons_self j h3 h4
        · exact hi
      · exact h.1 r (List.mem_cons_of_mem _ hr) j h3 h4
  · exact ⟨h.1, hX⟩

theorem addL_cons (v : V) (vs : List V) (S : NSt) :
    S.addL w0 w1 (v :: vs) = (onN v S (S.addI w0 w1)).addL w0 w1 vs := by
  change NSt.casesOn (motive := fun _ ↦ NSt) (onN v S (S.addI w0 w1)) (fun lo hi L X K ↦
    (NSt.mk lo hi L X K).addL w0 w1 vs) = _
  cases onN v S (S.addI w0 w1)
  rfl

theorem NamedIn.addL {N : VMap Unit} : ∀ {vs : List V} {S : NSt}, NamedIn w0 S N → (∀ v ∈ vs, N.contains v = true) →
    NamedIn w0 (S.addL w0 w1 vs) N
  | [], _, h, _ => h
  | v :: vs, S, h, hv => by
    rw [addL_cons]
    refine NamedIn.addL ?_ fun w hw ↦ hv w (List.mem_cons_of_mem _ hw)
    rcases onN_cases v S (S.addI w0 w1) with ⟨i, rfl, e⟩ | e
    · rw [e]
      exact h.addI (hv _ List.mem_cons_self)
    · rwa [e]

theorem k_addI (S : NSt) (i : ℕ) : (S.addI w0 w1 i).k = S.k := by
  obtain ⟨lo, hi, L, X, K⟩ := S
  simp only [NSt.addI, natSeqK_eq]
  cases Nat.ble (Nat.succ i) hi
  · cases Nat.beq i hi <;> rfl
  · rfl

theorem k_addL : ∀ (vs : List V) (S : NSt), (S.addL w0 w1 vs).k = S.k
  | [], _ => rfl
  | v :: vs, S => by
    rw [addL_cons, k_addL vs]
    rcases onN_cases v S (S.addI w0 w1) with ⟨i, -, e⟩ | e
    · rw [e, k_addI]
    · rw [e]

theorem k_setK (S : NSt) (K : List ℕ) : (S.setK K).k = K := by cases S; rfl

theorem NamedIn.setK {S : NSt} {N : VMap Unit} (h : NamedIn w0 S N) (K : List ℕ) : NamedIn w0 (S.setK K) N := by
  cases S; exact h

/-- Values named, then a statement's: `nameAll` holds both. -/
theorem NamedIn.addAll {S : NSt} {N : VMap Unit} (h : NamedIn w0 S N) {vs ws : List V} (hv : ∀ v ∈ vs, v ∈ ws) :
    NamedIn w0 (S.addL w0 w1 vs) (nameAll N ws) :=
  (h.mono fun v hv ↦ (contains_nameAll ws N v).mpr (Or.inr hv)).addL fun v h ↦
    (contains_nameAll ws N v).mpr (Or.inl (hv v h))

/-! ### The nonzero values -/

/-- The indices of `K` are among the nonzero values `M`. -/
def KIn (K : List ℕ) (M : VMap Unit) : Prop := ∀ i ∈ K, M.contains (V.n i) = true

theorem KIn.has {K : List ℕ} {M : VMap Unit} (h : KIn K M) {v : V} (hv : kHas ks K v = true) : M.contains v = true := by
  rcases onN_cases v false (fun i ↦ Bool.rec false (K.any (Nat.beq i)) (bitAt ks i)) with ⟨i, rfl, e⟩ | e
  · rw [kHas, e] at hv
    replace hv : K.any (Nat.beq i) = true := by cases h : bitAt ks i <;> rw [h] at hv <;> [cases hv; exact hv]
    rw [List.any_eq_true] at hv
    obtain ⟨j, hj, e⟩ := hv
    obtain rfl := Nat.eq_of_beq_eq_true e
    exact h _ hj
  · rw [kHas, e] at hv
    cases hv

theorem KIn.add {K : List ℕ} {M : VMap Unit} (h : KIn K M) {v : V} (hv : M.contains v = true) : KIn (kAdd ks v K) M := by
  rcases onN_cases v K (fun i ↦ Bool.rec K (i :: K) (bitAt ks i)) with ⟨i, rfl, e⟩ | e
  · rw [kAdd, e]
    cases bitAt ks i
    · exact h
    · exact List.forall_mem_cons.mpr ⟨hv, h⟩
  · rwa [kAdd, e]

theorem KIn.mono {K : List ℕ} {M M' : VMap Unit} (h : KIn K M) (hM : ∀ v, M.contains v = true → M'.contains v = true) :
    KIn K M' := fun i hi ↦ hM _ (h i hi)

theorem KIn.insert {K : List ℕ} {M : VMap Unit} (h : KIn K M) (v : V) : KIn K (M.insert v ()) :=
  h.mono fun w hw ↦ (contains_insert M v w).mpr (Or.inr hw)

theorem kIn_const {K : List ℕ} {M : VMap Unit} (h : KIn K M) (d : V) (c : E) :
    KIn (kConst ks d c K) (mulNzAtom M (.const d c)) := by
  rw [show mulNzAtom M (.const d c) = bif cnz c then M.insert d () else M from rfl, kConst]
  cases cnz c
  · cases onN d false (bitAt ks) <;> exact h
  · have hi := h.insert d
    cases onN d false (bitAt ks)
    · exact hi
    · exact hi.add ((contains_insert M d d).mpr (Or.inl rfl))

theorem mulNzAtom_mono (M : VMap Unit) (a : Atom) (v : V) (h : M.contains v = true) :
    (mulNzAtom M a).contains v = true := by
  cases a <;> simp only [mulNzAtom, Bool.cond_eq_ite] <;> (try split_ifs) <;> simp [contains_insert, h]

theorem kIn_mul {K : List ℕ} {M : VMap Unit} (h : KIn K M) (d a b : V) :
    KIn (kMul ks d a b K) (mulNzAtom M (.mul d a b)) := by
  have h' : KIn K (mulNzAtom M (.mul d a b)) := h.mono (mulNzAtom_mono M _)
  unfold kMul
  rcases K with _ | ⟨x, K⟩
  · exact h'
  change KIn (Bool.rec (Bool.rec (x :: K) _ _) _ _) _
  cases hd : kHas ks (x :: K) d
  · cases hab : (kHas ks (x :: K) a && kHas ks (x :: K) b)
    · exact h'
    · refine h'.add ?_
      rw [Bool.and_eq_true] at hab
      cases e : M.contains d <;>
        simp [mulNzAtom, h.has hab.1, h.has hab.2, contains_insert, e]
  · refine (h'.add ?_).add ?_ <;> simp only [mulNzAtom, h.has hd, Bool.cond_true, contains_insert] <;> simp

/-! ### The walk -/

/-- What a statement's walk to the state `S'` gives: its two checks hold, the state's values among those after it. -/
structure StepOk (isRead : V → V → ℕ → Bool) (w0 : ℕ) (S' : NSt) (N N' M : VMap Unit) (p : Bool × List V)
    (q : Bool × VMap Unit × List V) : Prop where
  sn : p.1 = true
  mn : q.1 = true
  named : NamedIn w0 S' (nameAll N p.2)
  named' : NamedIn w0 S' (nameAll N' q.2.2)
  nz : KIn S'.k q.2.1

variable {S S' : NSt} {N N' M : VMap Unit}

theorem recNone {α : Type} {b : Bool} {x y : α} (h : (Bool.rec none (some x) b : Option α) = some y) :
    b = true ∧ x = y := by
  cases b
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem atom_ok {a : Atom} (hN : NamedIn w0 S N) (hN' : NamedIn w0 S N') (hK : KIn S.k M)
    (h : nmAtom isRead w0 w1 ks S a = some S') :
    StepOk isRead w0 S' N N' M (snS isRead N (.atom a)) (mnS N' M (.atom a)) := by
  have gen : ∀ {vs : List V}, (∀ v ∈ vs, v ∈ atomNames a) → storeOk isRead N a = true → mulOk N' M a = true →
      ∀ {K : List ℕ}, KIn K (mulNzAtom M a) →
      StepOk isRead w0 ((S.addL w0 w1 vs).setK K) N N' M (snS isRead N (.atom a)) (mnS N' M (.atom a)) :=
    fun hv h1 h2 K hK ↦ ⟨h1, h2, (hN.addAll hv).setK K, (hN'.addAll hv).setK K, by rw [k_setK]; exact hK⟩
  have gen' : ∀ {vs : List V}, (∀ v ∈ vs, v ∈ atomNames a) → storeOk isRead N a = true → mulOk N' M a = true →
      StepOk isRead w0 (S.addL w0 w1 vs) N N' M (snS isRead N (.atom a)) (mnS N' M (.atom a)) := fun hv h1 h2 ↦
    ⟨h1, h2, hN.addAll hv, hN'.addAll hv, by rw [k_addL]; exact hK.mono (mulNzAtom_mono M a)⟩
  cases a with
  | const d c =>
    obtain rfl := Option.some.inj h
    exact gen (fun v hv ↦ hv) rfl rfl (kIn_const hK d c)
  | mul d x y =>
    obtain ⟨hc, rfl⟩ := recNone h
    refine gen (fun v hv ↦ hv) rfl ?_ (kIn_mul hK d x y)
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    simp only [mulOk, Bool.and_eq_true, Bool.or_eq_true]
    have f := fun v ↦ hN'.has (v := v)
    have g := fun v ↦ KIn.has (ks := ks) hK (v := v)
    exact ⟨hc.1.elim (fun h ↦ .inl (.inl (f _ h))) (·.elim (fun h ↦ .inl (.inr (g _ h))) (fun h ↦ .inr (g _ h))),
      hc.2.elim (fun h ↦ .inl (.inl (f _ h))) (·.elim (fun h ↦ .inl (.inr (g _ h))) (fun h ↦ .inr (g _ h)))⟩
  | load d p off =>
    obtain ⟨hc, rfl⟩ := recNone h
    refine gen' (fun v hv ↦ hv) ?_ rfl
    rw [Bool.or_eq_true] at hc
    simp only [storeOk, Bool.or_eq_true]
    exact hc.elim (fun h ↦ .inr (hN.has h)) .inl
  | keccak ins outs hint =>
    obtain rfl := Option.some.inj h
    exact gen' (fun v hv ↦ List.mem_append_right _ hv) rfl rfl
  | _ =>
    obtain rfl := Option.some.inj h
    exact gen' (fun v hv ↦ hv) rfl rfl

theorem bindSt_some {α : Type} {o : Option NSt} {f : NSt → Option α} {r : α} (h : bindSt o f = some r) :
    ∃ S, o = some S ∧ f S = some r := by
  cases o with
  | none => cases h
  | some S => exact ⟨S, rfl, h⟩

theorem bindArms_some {o : Option (ℕ × Option ℕ)} {f : ℕ → Option ℕ → Option NSt} {r : NSt}
    (h : bindArms o f = some r) : ∃ t m, o = some (t, m) ∧ f t m = some r := by
  cases o with
  | none => cases h
  | some x => exact ⟨x.1, x.2, rfl, h⟩

theorem armSt_named (h : NamedIn w0 S N) (t : ℕ) : NamedIn w0 (armSt S t) N := by
  obtain ⟨lo, hi, L, X, K⟩ := S
  refine ⟨fun r hr i h1 h2 ↦ ?_, h.2⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact absurd h2 (Nat.not_lt.mpr h1)
  · exact h.1 r hr i h1 h2

theorem armSt_k (S : NSt) (t : ℕ) : (armSt S t).k = S.k := by cases S; rfl

/-- Whether index `i` is among the arms' common bits, every index before the first arm. -/
def InMeet (w0 : ℕ) (m : Option ℕ) (i : ℕ) : Prop := ∀ X, m = some X → winHas w0 X i = true

theorem meet_in {m : Option ℕ} (hN : NamedIn w0 S N) {i : ℕ} (h : winHas w0 (meetX m S) i = true) :
    InMeet w0 m i ∧ N.contains (V.n i) = true := by
  obtain ⟨lo, hi, L, X, K⟩ := S
  cases m with
  | none => exact ⟨fun _ h ↦ (nomatch h), hN.2 i h⟩
  | some m =>
    obtain ⟨h1, h2⟩ := winHas_iff.mp h
    change (m &&& X).testBit (i - w0) = true at h2
    rw [Nat.testBit_and, Bool.and_eq_true] at h2
    exact ⟨fun _ e ↦ Option.some.inj e ▸ winHas_iff.mpr ⟨h1, h2.1⟩, hN.2 i (winHas_iff.mpr ⟨h1, h2.2⟩)⟩

/-- What a branch's arms' walk gives: every arm's checks hold; a common bit is a value every arm names. -/
structure ArmsOk (w0 : ℕ) (m m' : Option ℕ) (N N' : VMap Unit) (p q : Bool × List (List V)) : Prop where
  sn : p.1 = true
  mn : q.1 = true
  none : m' = none → m = none ∧ p.2 = [] ∧ q.2 = []
  meet : ∀ i, InMeet w0 m' i → InMeet w0 m i ∧ (∀ a ∈ p.2, (nameAll N a).contains (V.n i) = true) ∧
    ∀ a ∈ q.2, (nameAll N' a).contains (V.n i) = true

theorem armsOk_nil (m : Option ℕ) : ArmsOk w0 m m N N' (snA isRead N []) (mnA N' M []) :=
  ⟨rfl, rfl, fun h ↦ ⟨h, rfl, rfl⟩, fun _ h ↦ ⟨h, fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩⟩

theorem armStep_ok {a : List Stmt} {as : List (List Stmt)} {g : NSt → Option NSt}
    {next : ℕ → Option ℕ → Option (ℕ × Option ℕ)} {t t' : ℕ} {m m' : Option ℕ}
    (hg : ∀ {S'}, g (armSt S t) = some S' → StepOk isRead w0 S' N N' M (snL isRead N a) (mnL N' M a))
    (hnext : ∀ {t m}, next t m = some (t', m') → ArmsOk w0 m m' N N' (snA isRead N as) (mnA N' M as))
    (h : armStep S g next t m = some (t', m')) :
    ArmsOk w0 m m' N N' (snA isRead N (a :: as)) (mnA N' M (a :: as)) := by
  obtain ⟨S1, h1, h2⟩ := bindSt_some h
  simp only [natSeqK_eq] at h2
  have hs := hg h1
  have hn := hnext h2
  rw [snA_cons, mnA_cons]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨hs.sn, hn.sn⟩, Bool.and_eq_true_iff.mpr ⟨hs.mn, hn.mn⟩,
    fun e ↦ (by cases (hn.none e).1), fun i hi ↦ ?_⟩
  obtain ⟨h3, h4, h5⟩ := hn.meet i hi
  have h6 := h3 _ rfl
  exact ⟨(meet_in hs.named h6).1, List.forall_mem_cons.mpr ⟨(meet_in hs.named h6).2, h4⟩,
    List.forall_mem_cons.mpr ⟨(meet_in hs.named' h6).2, h5⟩⟩

theorem mem_common {N : VMap Unit} {v : V} : ∀ {as : List (List V)}, as ≠ [] →
    (∀ a ∈ as, (nameAll N a).contains v = true) → N.contains v = true ∨ v ∈ common N as
  | [], h, _ => absurd rfl h
  | a :: as, _, h => by
    cases hv : N.contains v
    · refine Or.inr ?_
      have hm : ∀ b ∈ a :: as, v ∈ b.filter fun v ↦ !N.contains v := fun b hb ↦ by
        refine List.mem_filter.mpr ⟨?_, by rw [hv]; rfl⟩
        exact ((contains_nameAll b N v).mp (h b hb)).resolve_right (by rw [hv]; exact Bool.false_ne_true)
      simp only [common, List.map_cons]
      refine List.mem_filter.mpr ⟨hm a List.mem_cons_self, List.all_eq_true.mpr fun b hb ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact List.contains_iff_mem.mpr (hm c (List.mem_cons_of_mem _ hc))
    · exact Or.inl rfl

/-- After a branch, the state's values are named: before it, or by every arm. -/
theorem join_named (h : NamedIn w0 S N) {t : ℕ} {m : Option ℕ} {as : List (List V)} (h0 : m = none → as = [])
    (hm : ∀ i, InMeet w0 m i → ∀ a ∈ as, (nameAll N a).contains (V.n i) = true) (hne : m ≠ none → as ≠ []) :
    NamedIn w0 (joinSt S t m) (nameAll N (common N as)) := by
  have h' := h.mono fun v hv ↦ (contains_nameAll (common N as) N v).mpr (Or.inr hv)
  obtain ⟨lo, hi, L, X, K⟩ := S
  simp only [joinSt, natSeqK_eq]
  refine ⟨fun r hr i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd h2 (Nat.not_lt.mpr h1)
    · exact h'.1 r hr i h1 h2
  · cases m with
    | none => exact h'.2 i hi
    | some m =>
      rw [contains_nameAll]
      exact (mem_common (hne (by simp)) (hm i fun _ e ↦ Option.some.inj e ▸ hi)).symm

theorem joinSt_k (S : NSt) (t : ℕ) (m : Option ℕ) : (joinSt S t m).k = S.k := by
  cases S; simp only [joinSt, natSeqK_eq]; rfl

theorem insert_mono (N : VMap Unit) (c : V) : ∀ v, N.contains v = true → (N.insert c ()).contains v = true :=
  fun v hv ↦ (contains_insert N c v).mpr (Or.inr hv)

theorem insert_nameAll {N : VMap Unit} {c : V} {vs : List V} :
    ∀ v, (nameAll (N.insert c ()) vs).contains v = true → (nameAll N (c :: vs)).contains v = true := fun v hv ↦ by
  rw [contains_nameAll, contains_insert] at hv
  rw [contains_nameAll, List.mem_cons]
  tauto

/-- A branch's state after its arms, from the arms' walk. -/
theorem branch_ok (h : NamedIn w0 S N) (h' : NamedIn w0 S N') {t : ℕ} {m : Option ℕ} {arms : List (List Stmt)}
    (hne : m ≠ none → arms ≠ []) (ha : ArmsOk w0 none m N N' (snA isRead N arms) (mnA N' M arms)) :
    NamedIn w0 (joinSt S t m) (nameAll N (common N (snA isRead N arms).2)) ∧
      NamedIn w0 (joinSt S t m) (nameAll N' (common N' (mnA N' M arms).2)) := by
  refine ⟨join_named h (fun e ↦ (ha.none e).2.1) (fun i hi ↦ (ha.meet i hi).2.1) fun e ↦ ?_,
    join_named h' (fun e ↦ (ha.none e).2.2) (fun i hi ↦ (ha.meet i hi).2.2) fun e ↦ ?_⟩
  · obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (hne e)
    rw [snA_cons]
    exact List.cons_ne_nil _ _
  · obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (hne e)
    rw [mnA_cons]
    exact List.cons_ne_nil _ _

mutual
theorem nmS_ok : ∀ (s : Stmt) {S S' : NSt} {N N' M : VMap Unit}, nmS isRead w0 w1 ks s S = some S' →
    NamedIn w0 S N → NamedIn w0 S N' → KIn S.k M → StepOk isRead w0 S' N N' M (snS isRead N s) (mnS N' M s)
  | .atom _, _, _, _, _, _, h, hN, hN', hK => atom_ok hN hN' hK h
  | .ite c z n, S, S', N, N', M, h, hN, hN', hK => by
    obtain ⟨t, m, ht, e⟩ := bindArms_some (o := armStep (S.addL w0 w1 [c]) (nmL isRead w0 w1 ks z)
      (armStep (S.addL w0 w1 [c]) (nmL isRead w0 w1 ks n) fun t m ↦ some (t, m)) (S.addL w0 w1 [c]).top none)
      (f := fun t m ↦ some (joinSt (S.addL w0 w1 [c]) t m)) h
    obtain rfl := Option.some.inj e
    have hc : ∀ {N : VMap Unit}, NamedIn w0 S N → NamedIn w0 (S.addL w0 w1 [c]) (N.insert c ()) := fun h ↦
      (h.mono (insert_mono _ c)).addL fun v hv ↦ (contains_insert _ c v).mpr (Or.inl (List.mem_singleton.mp hv))
    have hk : ∀ t, KIn (armSt (S.addL w0 w1 [c]) t).k M := fun t ↦ by rw [armSt_k, k_addL]; exact hK
    have ha : ArmsOk w0 none m (N.insert c ()) (N'.insert c ()) (snA isRead (N.insert c ()) [z, n]) (mnA (N'.insert c ()) M [z, n]) := by
      refine armStep_ok (fun h ↦ nmL_ok z h (armSt_named (hc hN) _) (armSt_named (hc hN') _) (hk _)) (fun h ↦ ?_) ht
      refine armStep_ok (fun h ↦ nmL_ok n h (armSt_named (hc hN) _) (armSt_named (hc hN') _) (hk _)) (fun h ↦ ?_) h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact armsOk_nil _
    obtain ⟨h1, h2⟩ := branch_ok (t := t) (hc hN) (hc hN') (fun _ ↦ List.cons_ne_nil _ _) ha
    have h3 := ha.sn
    have h4 := ha.mn
    simp only [snA, Bool.and_true] at h1 h3
    simp only [mnA, Bool.and_true] at h2 h4
    rw [snS_ite, mnS_ite]
    exact ⟨h3, h4, h1.mono insert_nameAll, h2.mono insert_nameAll, by rw [joinSt_k, k_addL]; exact hK⟩
  | .match_ x arms, S, S', N, N', M, h, hN, hN', hK => by
    obtain ⟨t, m, ht, e⟩ := bindArms_some (o := nmA isRead w0 w1 ks arms S S.top none)
      (f := fun t m ↦ some (joinSt S t m)) h
    obtain rfl := Option.some.inj e
    have ha := nmA_ok arms ht hN hN' hK
    obtain ⟨h1, h2⟩ := branch_ok (t := t) hN hN' (fun hm e ↦ hm (by subst e; exact (Prod.mk.inj (Option.some.inj ht)).2.symm)) ha
    rw [snS_match, mnS_match]
    exact ⟨ha.sn, ha.mn, h1, h2, by rw [joinSt_k]; exact hK⟩
  | .call _ _ _, _, _, _, _, _, h, hN, hN', hK => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hN.addAll fun _ h ↦ h, hN'.addAll fun _ h ↦ h, by rw [k_addL]; exact hK⟩
  | .callIf _ _ _, _, _, _, _, _, h, hN, hN', hK => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hN.addAll fun _ h ↦ h, hN'.addAll fun _ h ↦ h, by rw [k_addL]; exact hK⟩
  | .dispatch _ _ _ _, _, _, _, _, _, h, hN, hN', hK => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hN.addAll fun _ h ↦ h, hN'.addAll fun _ h ↦ h, by rw [k_addL]; exact hK⟩
  | .ret _, _, _, _, _, _, h, hN, hN', hK => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hN, hN', hK⟩

theorem nmL_ok : ∀ (ss : List Stmt) {S S' : NSt} {N N' M : VMap Unit}, nmL isRead w0 w1 ks ss S = some S' →
    NamedIn w0 S N → NamedIn w0 S N' → KIn S.k M → StepOk isRead w0 S' N N' M (snL isRead N ss) (mnL N' M ss)
  | [], _, _, _, _, _, h, hN, hN', hK => by
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, hN, hN', hK⟩
  | s :: ss, S, S', N, N', M, h, hN, hN', hK => by
    obtain ⟨S1, h1, h2⟩ := bindSt_some (o := nmS isRead w0 w1 ks s S) (f := nmL isRead w0 w1 ks ss) h
    have hs := nmS_ok s h1 hN hN' hK
    have hl := nmL_ok ss h2 hs.named hs.named' hs.nz
    rw [snL_cons, mnL_cons]
    exact ⟨Bool.and_eq_true_iff.mpr ⟨hs.sn, hl.sn⟩, Bool.and_eq_true_iff.mpr ⟨hs.mn, hl.mn⟩,
      by rw [nameAll_append]; exact hl.named, by rw [nameAll_append]; exact hl.named', hl.nz⟩

theorem nmA_ok : ∀ (arms : List (List Stmt)) {S : NSt} {N N' M : VMap Unit} {t t' : ℕ} {m m' : Option ℕ},
    nmA isRead w0 w1 ks arms S t m = some (t', m') → NamedIn w0 S N → NamedIn w0 S N' → KIn S.k M →
    ArmsOk w0 m m' N N' (snA isRead N arms) (mnA N' M arms)
  | [], _, _, _, _, _, _, _, _, h, _, _, _ => by cases Option.some.inj h; exact armsOk_nil _
  | a :: as, S, N, N', M, _, _, _, _, h, hN, hN', hK =>
    armStep_ok (g := nmL isRead w0 w1 ks a) (next := nmA isRead w0 w1 ks as S)
      (fun h ↦ nmL_ok a h (armSt_named hN _) (armSt_named hN' _) (by rw [armSt_k]; exact hK))
      (fun h ↦ nmA_ok as h hN hN' hK) h
end

theorem namePassB_ok {ks K : List ℕ} {fn : Fn} (h : namePassB isRead w0 w1 ks K fn = true) {nz : List V}
    (hK : ∀ i ∈ K, V.n i ∈ nz) : storesNamedB isRead fn = true ∧ mulNzB nz fn = true := by
  rw [namePassB, natSeqK_eq] at h
  obtain ⟨S', h⟩ := Option.isSome_iff_exists.mp h
  have h0 : ∀ N, NamedIn w0 (.mk 0 0 [] 0 K) N := fun N ↦ by
    refine ⟨fun r hr i h1 h2 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [List.mem_singleton.mp hr] at h2
      cases h2
    · simpa using (winHas_iff.mp hi).2
  have h1 := nmL_ok fn.body h ((h0 {}).addAll fun _ h ↦ h) ((h0 {}).addAll fun _ h ↦ h)
    (M := nameAll {} nz) (by rw [k_addL]; exact fun i hi ↦ (contains_nameAll nz {} _).mpr (Or.inl (hK i hi)))
  exact ⟨h1.sn, h1.mn⟩

/-! ### In pieces -/

theorem nmL_append : ∀ (as bs : List Stmt) (S : NSt),
    nmL isRead w0 w1 ks (as ++ bs) S = bindSt (nmL isRead w0 w1 ks as S) (nmL isRead w0 w1 ks bs)
  | [], _, _ => rfl
  | a :: as, bs, S => by
    change bindSt (nmS isRead w0 w1 ks a S) (nmL isRead w0 w1 ks (as ++ bs)) =
      bindSt (bindSt (nmS isRead w0 w1 ks a S) (nmL isRead w0 w1 ks as)) _
    cases nmS isRead w0 w1 ks a S with
    | none => rfl
    | some S => exact nmL_append as bs S

/-- **The walk of a long block cut in two**: `n` statements from statement `m`, to the state `S'`, then the rest. The
kernel keeps what it evaluated until a theorem ends, so the cuts bound a check's memory. -/
theorem nmL_cut {ss : List Stmt} {m : ℕ} (n : ℕ) (S' : NSt)
    (h : nmL isRead w0 w1 ks ((ss.drop m).take n) S = some S')
    (h' : (nmL isRead w0 w1 ks (ss.drop (m + n)) S').isSome = true) :
    (nmL isRead w0 w1 ks (ss.drop m) S).isSome = true := by
  rw [← List.take_append_drop n (ss.drop m), nmL_append, h, List.drop_drop]
  exact h'

/-- `namePassB` from the body's walk, `ks` the listed values' bits. -/
theorem namePassB_of_walk {l K : List ℕ} {fn : Fn} (ks : ℕ)
    (hk : l.foldr (fun i m ↦ Nat.lor (Nat.shiftLeft 1 i) m) 0 = ks)
    (h : (nmL isRead w0 w1 ks (fn.body.drop 0) (NSt.addL w0 w1 fn.params (.mk 0 0 [] 0 K))).isSome = true) :
    namePassB isRead w0 w1 l K fn = true := by
  rw [namePassB, natSeqK_eq, hk]
  exact h

/-- **The pass checks the stores.** -/
theorem namePassB_stores {ks K : List ℕ} {fn : Fn} (h : namePassB isRead w0 w1 ks K fn = true) :
    storesNamedB isRead fn = true := (namePassB_ok h (nz := K.map V.n) fun _ hi ↦ List.mem_map_of_mem hi).1

/-- **The pass checks the back-solved products.** -/
theorem namePassB_mulNz {ks K : List ℕ} {fn : Fn} (h : namePassB isRead w0 w1 ks K fn = true) {nz : List V}
    (hK : (K.all fun i ↦ nz.contains (V.n i)) = true) : mulNzB nz fn = true :=
  (namePassB_ok h fun i hi ↦ List.contains_iff_mem.mp (List.all_eq_true.mp hK i hi)).2

end Sound

end

end LeanVM.Guest.Res

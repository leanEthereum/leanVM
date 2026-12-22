module

public import ProverAsm.Commit.X64.RunLayers.Kit

/-!
# What the closures of `run_layers` share: a walk's tests, read as numbers

A group's last lanes go through code that tests lane counts against `n` many times over, and a walk
forks at each test, so most of its leaves take tests that no lane count passes. The tests compare
words that are `c + u` for the group's lane `c` or plain numbers `u`, both small.

`affS A nz s` reads the word `s` as `c + u` (`(true, u)`) or `u` (`(false, u)`), the ghosts read by
`A`; `affB A nz b` decides the test `b` from the readings (`nz`: ghosts known nonzero). `affS_sound`,
`affB_sound`: the readings are the values when `A`'s are and `c` leaves room above. A leaf whose list
of tests `Refutes` the readings is never reached (`not_condsOk`); with the ghosts read for a lane
count (`Reads`), a leaf refuted for a list of counts is not reached for a count of the list
(`unreached`), and a reached one's count is in the list it does not refute (`live_of`).
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- A word read as `c + u` (`(true, u)`) or `u` (`(false, u)`). -/
abbrev Aff := Bool × Nat

/-- The reading's value, `c` the unknown. -/
def Aff.val (c : Nat) (x : Aff) : Nat := (if x.1 then c else 0) + x.2

/-- A reading whose number is below `2 ^ 32`. -/
def small (x : Aff) : Option Aff := if x.2 < 2 ^ 32 then some x else none

/-- An operation on two readings; `e`: the operands are the same word. -/
def affBin (op : BinOp) (w : Width) (e : Bool) (oy oz : Option Aff) : Option Aff :=
  match op, w, oy, oz with
  | .add, .W64, some (a, u), some (b, v) => if a && b then none else small (a || b, u + v)
  | .sub, .W64, some (a, u), some (b, v) =>
    if v ≤ u && (a || !b) then small (a && !b, u - v) else none
  | .mul, .W64, some (false, u), some (false, v) => small (false, u * v)
  | .shl, .W32, some (false, u), some (false, v) => if v < 32 then small (false, u * 2 ^ v) else none
  | .and, .W64, some x, _ => if e then some x else none
  | _, _, _, _ => none

/-- An operation on one reading. -/
def affUn (op : UnOp) (w : Width) (oy : Option Aff) : Option Aff :=
  match op, w, oy with
  | .trunc, .W32, some (false, u) => some (false, u)
  | _, _, _ => none

/-- A comparison of two readings of the same kind; `z`: the first operand is a ghost known nonzero
anded with itself, the second `0`. -/
def affCmp (op : CmpOp) (w : Width) (z : Bool) (oy oz : Option Aff) : Option Bool :=
  match op, w, oy, oz with
  | .eq, .W64, some (a, u), some (b, v) => if a == b then some (u == v) else none
  | .eq, .W64, _, _ => if z then some false else none
  | .ult, .W64, some (a, u), some (b, v) => if a == b then some (decide (u < v)) else none
  | _, _, _, _ => none

/-- The operands `y`, `z` of an equality: `y` a ghost of `nz` anded with itself, `z` zero. -/
def nzAnd (nz : List Nat) (y z : Sym) : Bool :=
  match y, z with
  | .bin .and .W64 (.var j) (.var j'), .lit 0 => j == j' && nz.contains j
  | _, _ => false

mutual
/-- **A word's reading.** -/
def affS (A : Nat → Option Aff) (nz : List Nat) : Sym → Option Aff
  | .lit n => small (false, n)
  | .var j => A j
  | .bin op w y z => affBin op w (y == z) (affS A nz y) (affS A nz z)
  | .un op w y => affUn op w (affS A nz y)
  | .ite b y z => match affB A nz b with
    | some true => affS A nz y
    | some false => affS A nz z
    | none => none
  | _ => none

/-- **A test, decided.** -/
def affB (A : Nat → Option Aff) (nz : List Nat) : SBool → Option Bool
  | .cmp op w y z => affCmp op w (nzAnd nz y z) (affS A nz y) (affS A nz z)
  | .not b => (affB A nz b).map (!·)
  | .and b c => match affB A nz b, affB A nz c with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .or b c => match affB A nz b, affB A nz c with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | _, _ => none
  | _ => none
end

/-- **A leaf's tests refuted**: one is decided against its outcome. -/
def Refutes (A : Nat → Option Aff) (nz : List Nat) (cs : List (SBool × Bool)) : Bool :=
  cs.any fun p => affB A nz p.1 == some (!p.2)

section
variable {c : Nat}

/-- A reading's value below `2 ^ 64`. -/
theorem val_lt {x : Aff} (hx : x.2 < 2 ^ 32) (hc : c + 2 ^ 32 ≤ 2 ^ 64) : x.val c < 2 ^ 64 := by
  unfold Aff.val
  split <;> omega

/-- The readings that are values of `c`. -/
def Sound (c : Nat) (o : Option Aff) (v : BitVec 64) : Prop :=
  ∀ x, o = some x → x.2 < 2 ^ 32 ∧ v = BitVec.ofNat 64 (x.val c)

theorem small_sound {x y : Aff} (h : small x = some y) : y = x ∧ y.2 < 2 ^ 32 := by
  unfold small at h
  split at h
  · exact ⟨(Option.some.inj h).symm, by cases h; assumption⟩
  · cases h

theorem affBin_sound (hc : c + 2 ^ 32 ≤ 2 ^ 64) {op : BinOp} {w : Width} {e : Bool}
    {oy oz : Option Aff} {vy vz : BitVec 64} (hy : Sound c oy vy) (hz : Sound c oz vz)
    (he : e = true → vy = vz) : Sound c (affBin op w e oy oz) (BinOp.apply op w vy vz) := by
  intro x h
  unfold affBin at h
  split at h
  · rename_i a u b v
    obtain ⟨hu, ey⟩ := hy _ rfl
    obtain ⟨hv, ez⟩ := hz _ rfl
    split at h
    · cases h
    · rename_i hab
      obtain ⟨rfl, hx⟩ := small_sound h
      refine ⟨hx, ?_⟩
      rw [add64, ey, ez, ← BitVec.ofNat_add]
      congr 1
      unfold Aff.val
      cases a <;> cases b <;> simp_all <;> omega
  · rename_i a u b v
    obtain ⟨hu, ey⟩ := hy _ rfl
    obtain ⟨hv, ez⟩ := hz _ rfl
    split at h
    · rename_i hab
      obtain ⟨rfl, hx⟩ := small_sound h
      refine ⟨hx, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hab
      have hl : Aff.val c (b, v) ≤ Aff.val c (a, u) := by
        unfold Aff.val
        cases a <;> cases b <;> simp_all
        omega
      rw [sub64, ey, ez, ofNat_sub hl (val_lt hu hc)]
      congr 1
      unfold Aff.val
      cases a <;> cases b <;> simp_all <;> omega
    · cases h
  · rename_i u v
    obtain ⟨hu, ey⟩ := hy _ rfl
    obtain ⟨hv, ez⟩ := hz _ rfl
    obtain ⟨rfl, hx⟩ := small_sound h
    refine ⟨hx, ?_⟩
    rw [mul64, ey, ez, ← BitVec.ofNat_mul]
    simp [Aff.val]
  · rename_i u v
    obtain ⟨hu, ey⟩ := hy _ rfl
    obtain ⟨hv, ez⟩ := hz _ rfl
    split at h
    · rename_i hv32
      obtain ⟨rfl, hx⟩ := small_sound h
      refine ⟨hx, ?_⟩
      simp only [Aff.val, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ey ez hx ⊢
      rw [ey, ez]
      apply BitVec.eq_of_toNat_eq
      have h8 : (low .W8 (BitVec.ofNat 64 v)).toNat = v := by
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt (by omega : v < 2 ^ 8)]
      have h31 : v &&& 31 = v := by
        rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt hv32]
      have hpos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hu32 : u < 2 ^ 32 := lt_of_le_of_lt (Nat.le_mul_of_pos_right u hpos) hx
      simp only [BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.toNat_setWidth,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat] at h8 ⊢
      simp only [h8, h31, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hu32, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show u * 2 ^ v < 2 ^ 64 by omega)]
    · cases h
  · rename_i x' _
    split at h
    · rename_i hee
      cases h
      obtain ⟨hu, ey⟩ := hy _ rfl
      refine ⟨hu, ?_⟩
      rw [and64, ← he hee, BitVec.and_self, ey]
    · cases h
  · cases h

theorem affUn_sound {op : UnOp} {w : Width} {oy : Option Aff} {vy : BitVec 64}
    (hy : Sound c oy vy) : Sound c (affUn op w oy) (UnOp.apply op w vy) := by
  intro x h
  unfold affUn at h
  split at h
  · rename_i u
    cases h
    obtain ⟨hu, ey⟩ := hy _ rfl
    refine ⟨hu, ?_⟩
    simp only [Aff.val, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at ey ⊢
    rw [ey]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : u < 2 ^ 64), Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt (by omega)]
  · cases h

theorem affCmp_sound (hc : c + 2 ^ 32 ≤ 2 ^ 64) {op : CmpOp} {w : Width} {z : Bool}
    {oy oz : Option Aff} {vy vz : BitVec 64} (hy : Sound c oy vy) (hz : Sound c oz vz)
    (hzv : z = true → op = .eq → (vy == vz) = false) {r : Bool} (h : affCmp op w z oy oz = some r) :
    CmpOp.apply op w vy vz = r := by
  unfold affCmp at h
  split at h
  · rename_i a u b v
    obtain ⟨hu, ey⟩ := hy _ rfl
    obtain ⟨hv, ez⟩ := hz _ rfl
    split at h
    · rename_i hab
      cases h
      rw [eq64, ey, ez]
      have h1 := val_lt (c := c) hu hc
      have h2 := val_lt (c := c) hv hc
      simp only [beq_iff_eq] at hab
      subst hab
      by_cases huv : u = v
      · subst huv; simp
      · have hne : Aff.val c (a, u) ≠ Aff.val c (a, v) := by unfold Aff.val; split <;> omega
        rw [show (u == v) = false by simpa using huv, beq_eq_false_iff_ne]
        intro he
        apply hne
        have := congrArg BitVec.toNat he
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    · cases h
  · split at h
    · rename_i hz1
      cases h
      exact (eq64 vy vz).trans (hzv hz1 rfl)
    · cases h
  · rename_i a u b v
    obtain ⟨hu, ey⟩ := hy _ rfl
    obtain ⟨hv, ez⟩ := hz _ rfl
    split at h
    · rename_i hab
      cases h
      have h1 := val_lt (c := c) hu hc
      have h2 := val_lt (c := c) hv hc
      simp only [beq_iff_eq] at hab
      subst hab
      rw [ult64, ey, ez, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h2]
      unfold Aff.val
      by_cases huv : u < v <;> simp [huv]
    · cases h
  · cases h

variable [Kraken.Labels] {E : Env} {A : Nat → Option Aff} {nz : List Nat}

theorem nzAnd_sound (hnz : ∀ j ∈ nz, E.vars j ≠ 0) {y z : Sym} (h : nzAnd nz y z = true) :
    (y.eval E == z.eval E) = false := by
  unfold nzAnd at h
  split at h
  · rename_i j j'
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    obtain ⟨rfl, hj⟩ := h
    show (BinOp.apply .and .W64 (E.vars j) (E.vars j) == BitVec.ofNat 64 0) = false
    rw [and64, BitVec.and_self]
    simpa using hnz j hj
  · cases h

mutual
/-- **A word's reading is its value.** -/
theorem affS_sound (hA : ∀ j, Sound c (A j) (E.vars j)) (hnz : ∀ j ∈ nz, E.vars j ≠ 0)
    (hc : c + 2 ^ 32 ≤ 2 ^ 64) : ∀ s : Sym, Sound c (affS A nz s) (s.eval E)
  | .lit n => fun x h => by
    obtain ⟨rfl, hx⟩ := small_sound h
    exact ⟨hx, by simp [Aff.val, Sym.eval]⟩
  | .var j => hA j
  | .bin op w y z => affBin_sound hc (affS_sound hA hnz hc y) (affS_sound hA hnz hc z)
      fun he => by rw [beq_iff_eq.mp he]
  | .un op w y => affUn_sound (affS_sound hA hnz hc y)
  | .ite b y z => fun x h => by
    simp only [affS] at h
    split at h
    · rename_i hb
      obtain ⟨h1, h2⟩ := affS_sound hA hnz hc y x h
      refine ⟨h1, ?_⟩
      simp only [Sym.eval, affB_sound hA hnz hc b true hb, ↓reduceIte]
      exact h2
    · rename_i hb
      obtain ⟨h1, h2⟩ := affS_sound hA hnz hc z x h
      refine ⟨h1, ?_⟩
      simp only [Sym.eval, affB_sound hA hnz hc b false hb, Bool.false_eq_true, ↓reduceIte]
      exact h2
    · cases h
  | .reg _ => fun x h => by simp [affS] at h
  | .ptr _ _ => fun x h => by simp [affS] at h
  | .label _ => fun x h => by simp [affS] at h
  | .load _ _ _ => fun x h => by simp [affS] at h
  | .loadx _ _ _ _ => fun x h => by simp [affS] at h
  | .retAddr => fun x h => by simp [affS] at h
  | .vreg _ _ => fun x h => by simp [affS] at h
  | .tern _ _ _ _ _ => fun x h => by simp [affS] at h

/-- **A test's decision is its value.** -/
theorem affB_sound (hA : ∀ j, Sound c (A j) (E.vars j)) (hnz : ∀ j ∈ nz, E.vars j ≠ 0)
    (hc : c + 2 ^ 32 ≤ 2 ^ 64) : ∀ b : SBool, ∀ r, affB A nz b = some r → b.eval E = r
  | .cmp op w y z, r, h => affCmp_sound hc (affS_sound hA hnz hc y) (affS_sound hA hnz hc z)
      (fun hz _ => nzAnd_sound hnz hz) h
  | .not b, r, h => by
    simp only [affB, Option.map_eq_some_iff] at h
    obtain ⟨r', h', rfl⟩ := h
    show (!b.eval E) = _
    rw [affB_sound hA hnz hc b r' h']
  | .and b b', r, h => by
    have h1 := affB_sound hA hnz hc b
    have h2 := affB_sound hA hnz hc b'
    show (b.eval E && b'.eval E) = r
    simp only [affB] at h
    rcases e1 : affB A nz b with _ | ⟨_ | _⟩ <;> rcases e2 : affB A nz b' with _ | ⟨_ | _⟩ <;>
      simp only [e1, e2, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first | simp [h1 _ e1, h2 _ e2] | simp [h1 _ e1] | simp [h2 _ e2]
  | .or b b', r, h => by
    have h1 := affB_sound hA hnz hc b
    have h2 := affB_sound hA hnz hc b'
    show (b.eval E || b'.eval E) = r
    simp only [affB] at h
    rcases e1 : affB A nz b with _ | ⟨_ | _⟩ <;> rcases e2 : affB A nz b' with _ | ⟨_ | _⟩ <;>
      simp only [e1, e2, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      first | simp [h1 _ e1, h2 _ e2] | simp [h1 _ e1] | simp [h2 _ e2]
  | .lit _, r, h => by simp [affB] at h
  | .beq _ _, r, h => by simp [affB] at h
  | .ite _ _ _, r, h => by simp [affB] at h
  | .msb _ _, r, h => by simp [affB] at h
  | .flagCF, r, h => by simp [affB] at h
  | .flagZF, r, h => by simp [affB] at h
  | .flagSF, r, h => by simp [affB] at h
  | .flagOF, r, h => by simp [affB] at h
end

/-- **A refuted leaf is never reached.** -/
theorem not_condsOk (hA : ∀ j, Sound c (A j) (E.vars j)) (hnz : ∀ j ∈ nz, E.vars j ≠ 0)
    (hc : c + 2 ^ 32 ≤ 2 ^ 64) {cs : List (SBool × Bool)} (h : Refutes A nz cs = true) :
    ¬CondsOk E cs := by
  intro hcs
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
  have hv := affB_sound hA hnz hc p.1 _ (beq_iff_eq.mp he)
  have hok : p.1.eval E = p.2 := by
    clear h he hv
    induction cs with
    | nil => cases hp
    | cons q l ih =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hcs.1
      · exact ih hcs.2 hp
  rw [hok] at hv
  cases h2 : p.2 <;> simp [h2] at hv

end


/-! ## A walk's leaves read for a lane count -/

section
variable [Kraken.Labels] {E : Env} {c : Nat}

/-- **The readings `A` are the ghosts' values** for lane `c`. -/
def Reads (A : Nat → Option Aff) (c : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ j x, A j = some x → x.2 < 2 ^ 32 ∧ g j = BitVec.ofNat 64 (x.val c)

/-- **An unreached leaf**: its tests refuted for every count of `R`, the ghosts read for a count
`r ∈ R`. -/
theorem unreached {A : Nat → Nat → Option Aff} {nz : List Nat} {R : List Nat} {r : Nat}
    {cs : List (SBool × Bool)} (hd : R.all (fun r => Refutes (A r) nz cs) = true) (hr : r ∈ R)
    (hv : Reads (A r) c E.vars) (hnz : ∀ j ∈ nz, E.vars j ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64) :
    ¬CondsOk E cs :=
  not_condsOk (A := A r) (fun j x h => hv j x h) hnz hc (List.all_eq_true.mp hd r hr)

omit [Kraken.Labels] in
/-- **A count below `b`**: either in the list `R` or in its complement in `0 … b - 1`. -/
theorem mem_or_not {r b : Nat} (hr : r < b) (R : List Nat) :
    r ∈ R ∨ r ∈ (List.range b).filter (fun x => !R.contains x) := by
  by_cases h : r ∈ R
  · exact .inl h
  · exact .inr (List.mem_filter.mpr ⟨List.mem_range.mpr hr, by simpa using h⟩)

/-- **A reached leaf's count**: in `R`, when its tests refute every other count below `b`. -/
theorem live_of {A : Nat → Nat → Option Aff} {nz : List Nat} {R : List Nat} {r b : Nat}
    {cs : List (SBool × Bool)}
    (hd : ((List.range b).filter (fun x => !R.contains x)).all (fun r => Refutes (A r) nz cs) = true)
    (hr : r < b) (hv : Reads (A r) c E.vars) (hnz : ∀ j ∈ nz, E.vars j ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64)
    (hcs : CondsOk E cs) : r ∈ R :=
  (mem_or_not hr R).resolve_right fun h => unreached hd h hv hnz hc hcs

/-- **A word's value from its reading.** -/
theorem aff_eval {A : Nat → Option Aff} {nz : List Nat} (hv : Reads A c E.vars)
    (hnz : ∀ j ∈ nz, E.vars j ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64) {s : Sym} {x : Aff}
    (h : affS A nz s = some x) : s.eval E = BitVec.ofNat 64 (x.val c) :=
  (affS_sound (fun j y hy => hv j y hy) hnz hc s x h).2

/-- **The readings `A'` after an edge `σ`** from the readings `A`: each ghost of `D` that `A'` reads,
`σ`'s word for it read so. -/
def readsOk (A A' : Nat → Option Aff) (nz : List Nat) (σ : List (Nat × Sym)) (D : List Nat) : Bool :=
  D.all fun j => match A' j with
    | none => true
    | some x => affS A nz (sv σ j) == some x

theorem reads_gOf {A A' : Nat → Option Aff} {nz : List Nat} {σ : List (Nat × Sym)} {D : List Nat}
    (hD : ∀ j x, A' j = some x → j ∈ D) (hchk : readsOk A A' nz σ D = true) (hv : Reads A c E.vars)
    (hnz : ∀ j ∈ nz, E.vars j ≠ 0) (hc : c + 2 ^ 32 ≤ 2 ^ 64) : Reads A' c (gOf σ E) := by
  intro j x hx
  have := List.all_eq_true.mp hchk j (hD j x hx)
  rw [hx] at this
  exact affS_sound (fun j y hy => hv j y hy) hnz hc (sv σ j) x (beq_iff_eq.mp this)

end

end

end ProverAsm.Commit.X64.RunLayers

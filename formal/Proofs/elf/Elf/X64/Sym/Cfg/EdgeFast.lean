module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Mem

/-!
# A faster form of `edgeOk2` for the kernel

`edgeOk2` checks each word of the target cut byte by byte: `findWrite` from the leaf's newest write,
through `Decidable` instances at every write it passes, and reads the substitution by `List.lookup`,
which walks the whole of it for a ghost it does not give. A cut that carries a few hundred words over
leaves of a few hundred writes costs the kernel seconds per edge (`first_nonce`'s round edges: 20 s).

`edgeOkF k0` is `edgeOk2` with each word checked once: the newest write overlapping it, found by raw
`Nat` tests (`overlapK`, `overlapS`), past the leaf's writes when they all end before the word
(`hiK`), must cover the word from its start with the word's value; then every byte is that write's
(`findWrite_some`). The word's region and value go through the substitution by `svKm k0`: `sv` by
`Nat.beq`, and a ghost below `k0` itself, `edgeOkF` checking that every ghost `σ` gives is from
`k0 ≥ 18` (`k0 = 18` always fits). Compiled code (`heavy_decide`'s compiled mode) runs the readable forms
(`@[csimp]`).

- `edgeOk2_of_edgeOkF`: the fast check implies `edgeOk2`;
- `At2.nextF`: `At2.next` from the fast check, so a proof switches by replacing `edgeOk2` with
  `edgeOkF k0` in its check;
- `edgeOkF_aliases`: the check does not read the target's aliases, so edges into cuts that differ
  only there (a pointer's offset into a region) are checked once.
-/

namespace NativeRustcX64.Sym.Cfg


@[expose] public section

/-- The newest write of `ws` overlapping bytes `[o, o + n)` of region `r`: `firstOverlap` by the
recursors and raw `Nat` tests. -/
noncomputable def overlapK (r o n : Nat) (ws : List Write) : Option Write :=
  List.rec (motive := fun _ => Option Write) none
    (fun w _ ih => Bool.rec (motive := fun _ => Option Write) ih (some w)
      (Nat.beq w.r r && (Nat.blt w.off (Nat.add o n) && Nat.blt o (Nat.add w.off w.n)))) ws

end

public section

theorem overlapK_eq (r o n : Nat) (ws : List Write) : overlapK r o n ws = firstOverlap r o n ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [firstOverlap_cons, ← ih]
    show Bool.rec (motive := fun _ => Option Write) (overlapK r o n ws) (some w)
      (Nat.beq w.r r && (Nat.blt w.off (Nat.add o n) && Nat.blt o (Nat.add w.off w.n))) = _
    have hb : (Nat.beq w.r r && (Nat.blt w.off (Nat.add o n) && Nat.blt o (Nat.add w.off w.n))) =
        decide (w.r = r ∧ w.off < o + n ∧ o < w.off + w.n) := by
      rw [Nat.add_eq, Nat.add_eq]
      congr 1
    rw [hb]
    by_cases h : w.r = r ∧ w.off < o + n ∧ o < w.off + w.n
    · simp only [h, decide_true, and_self, ↓reduceIte]
    · simp only [h, decide_false, ↓reduceIte]

@[csimp] theorem overlapK_eq_csimp : @overlapK = @firstOverlap := by
  funext r o n ws
  exact overlapK_eq r o n ws

/-- Ghost `j` under `σ`: `sv` by the recursors and `Nat.beq`. -/
@[expose] noncomputable def svK (σ : List (Nat × Sym)) (j : Nat) : Sym :=
  List.rec (motive := fun _ => Sym) (.var j)
    (fun q _ ih => Bool.rec (motive := fun _ => Sym) ih q.2 (Nat.beq q.1 j)) σ

theorem svK_eq (σ : List (Nat × Sym)) (j : Nat) : svK σ j = sv σ j := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    show Bool.rec (motive := fun _ => Sym) (svK σ j) q.2 (Nat.beq q.1 j) = _
    rw [ih, sv, sv, List.lookup_cons]
    by_cases h : q.1 = j
    · rw [show Nat.beq q.1 j = true from by simpa using h]
      subst h
      simp
    · rw [show Nat.beq q.1 j = false from by
        cases hb : Nat.beq q.1 j
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h]
      have : (j == q.1) = false := by simpa using Ne.symm h
      simp only [this]

@[csimp] theorem svK_eq_csimp : @svK = @sv := by
  funext σ j
  exact svK_eq σ j

/-- Ghost `j` under `σ` whose ghosts are all from `k0`: below it, `j` itself. -/
@[expose] def svKm (k0 : Nat) (σ : List (Nat × Sym)) (j : Nat) : Sym :=
  if j < k0 then .var j else svK σ j

theorem svKm_eq {k0 : Nat} {σ : List (Nat × Sym)} (h : σ.all (fun q => Nat.ble k0 q.1) = true)
    (j : Nat) : svKm k0 σ j = sv σ j := by
  unfold svKm
  split
  · rename_i hj
    have : σ.lookup j = none := by
      induction σ with
      | nil => rfl
      | cons q σ ih =>
        simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h
        rw [List.lookup_cons, show (j == q.1) = false by simpa using (by omega : j ≠ q.1)]
        exact ih h.2
    simp [sv, this]
  · exact svK_eq σ j

/-- The end of region `r`'s bytes the writes `ws` cover: the largest `off + n` among them. -/
@[expose] noncomputable def hiK (r : Nat) (ws : List Write) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih (Nat.max ih (Nat.add w.off w.n))
      (Nat.beq w.r r)) ws

theorem firstOverlap_of_hiK {r o n : Nat} {ws : List Write} (h : hiK r ws ≤ o) :
    firstOverlap r o n ws = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [firstOverlap_cons]
    have h' : Bool.rec (motive := fun _ => Nat) (hiK r ws) (Nat.max (hiK r ws) (Nat.add w.off w.n))
        (Nat.beq w.r r) ≤ o := h
    by_cases hr : w.r = r
    · rw [show Nat.beq w.r r = true by simpa using hr] at h'
      have hm : Nat.max (hiK r ws) (Nat.add w.off w.n) = max (hiK r ws) (w.off + w.n) := rfl
      have h'' : max (hiK r ws) (w.off + w.n) ≤ o := hm ▸ h'
      rw [ite_eq_right_iff.mpr fun h => absurd h (by omega)]
      exact ih (by omega)
    · have hb : Nat.beq w.r r = false := by
        cases hb : Nat.beq w.r r
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hr
      rw [hb] at h'
      rw [ite_eq_right_iff.mpr fun h => absurd h.1 hr]
      exact ih h'

/-- The newest write overlapping `[o, o + n)` of region `r` in the leaf's writes, then its known
words: `overlapK` of their append, without the append, and past the leaf's writes when they all end
at or before `o` in region `r` (`hiK`, which the kernel computes once per region and leaf). -/
@[expose] noncomputable def overlapS (r o n : Nat) (S : SState) : Option Write :=
  Bool.rec (motive := fun _ => Option Write)
    (Option.rec (motive := fun _ => Option Write) (overlapK r o n S.known) some (overlapK r o n S.mem))
    (overlapK r o n S.known) (Nat.ble (hiK r S.mem) o)

theorem overlapK_append (r o n : Nat) (l1 l2 : List Write) :
    overlapK r o n (l1 ++ l2) =
      Option.rec (motive := fun _ => Option Write) (overlapK r o n l2) some (overlapK r o n l1) := by
  induction l1 with
  | nil => rfl
  | cons w l ih =>
    show Bool.rec (motive := fun _ => Option Write) (overlapK r o n (l ++ l2)) (some w) _ =
      Option.rec (motive := fun _ => Option Write) (overlapK r o n l2) some
        (Bool.rec (motive := fun _ => Option Write) (overlapK r o n l) (some w) _)
    cases (Nat.beq w.r r && (Nat.blt w.off (Nat.add o n) && Nat.blt o (Nat.add w.off w.n)))
    · exact ih
    · rfl

theorem overlapS_eq (r o n : Nat) (S : SState) :
    overlapS r o n S = firstOverlap r o n (S.mem ++ S.known) := by
  rw [← overlapK_eq, overlapK_append]
  unfold overlapS
  cases hb : Nat.ble (hiK r S.mem) o
  · rfl
  · show overlapK r o n S.known = _
    rw [overlapK_eq r o n S.mem, firstOverlap_of_hiK (by simpa using hb)]

/-- `overlapS` as compiled code runs it. -/
@[expose] def overlapSC (r o n : Nat) (S : SState) : Option Write := firstOverlap r o n (S.mem ++ S.known)

@[csimp] theorem overlapS_eq_csimp : @overlapS = @overlapSC := by
  funext r o n S
  exact overlapS_eq r o n S

/-- `B`'s region `r` as one of `A`'s: `rmap` with no excluded ghost, by `svK`. -/
@[expose] def rmapK (k0 : Nat) (σ : List (Nat × Sym)) (A B : Cut) (r : Nat) : Option Nat :=
  match B.rs[r]? with
  | some (v, _) => match svKm k0 σ v with
    | .var u => findVar u A.rs
    | _ => none
  | none => none

theorem rmapK_eq {k0 : Nat} {σ : List (Nat × Sym)} (h : σ.all (fun q => Nat.ble k0 q.1) = true)
    (A B : Cut) (r : Nat) : rmapK k0 σ A B r = rmap σ [] A B r := by
  unfold rmapK rmap
  cases B.rs[r]? with
  | none => rfl
  | some q =>
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, svKm_eq h]
    cases sv σ q.1 <;> rfl

/-- `tsub` with no excluded ghost, a ghost and a literal by `svK`. -/
@[expose] def tsubW (k0 : Nat) (σ : List (Nat × Sym)) (A B : Cut) : Sym → Option Sym
  | .var j => some (svKm k0 σ j)
  | .lit n => some (.lit n)
  | v => tsub σ [] A B v

theorem tsubW_eq {k0 : Nat} {σ : List (Nat × Sym)} (h : σ.all (fun q => Nat.ble k0 q.1) = true)
    (A B : Cut) (v : Sym) : tsubW k0 σ A B v = tsub σ [] A B v := by
  unfold tsubW
  split
  · simp [tsub, svKm_eq h]
  · rfl
  · rfl

end

@[expose] public section

/-- `B`'s word `w`, rewritten, is the newest write over it, from its start, of its value. -/
def wordOkF (k0 : Nat) (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (w : Write) : Bool :=
  match rmapK k0 σ A B w.r, tsubW k0 σ A B w.v with
  | some r', some v => decide (w.off + w.n ≤ sizeAt A r') &&
      match overlapS r' w.off w.n S with
      | some u => Nat.beq u.off w.off && Nat.ble w.n u.n && u.v == v
      | none => false
  | _, _ => false

/-- `edgeOk2` with the words by `wordOkF`, `σ`'s ghosts all from `k0 ≥ 18`. -/
def edgeOkF (k0 : Nat) (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  (Nat.ble 18 k0 && σ.all (fun q => Nat.ble k0 q.1)) && B.regs.all (regOk σ [] A.toCut B.toCut S) &&
    B.vregs.all (vregOk σ [] A.toCut B.toCut S) &&
    B.words.all (wordOkF k0 σ A.toCut B.toCut S) && inherits σ [] A.toCut B.toCut p &&
    roOk σ [] A.toCut B.toCut p && writesWithin S lim && bornOk σ [] A B p && labelsOk σ [] A B

end

public section

theorem wordOk_of_wordOkF {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut} {S : SState}
    (hk : σ.all (fun q => Nat.ble k0 q.1) = true) {w : Write} (h : wordOkF k0 σ A B S w = true) :
    wordOk σ [] A B S w = true := by
  unfold wordOkF at h
  unfold wordOk
  rw [rmapK_eq hk, tsubW_eq hk] at h
  split at h
  · rename_i r' v h1 h2
    simp only [h1, h2]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨hsz, hw⟩ := h
    refine ⟨hsz, List.all_eq_true.mpr fun i hi => ?_⟩
    rw [List.mem_range] at hi
    split at hw
    · rename_i u hu
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at hw
      obtain ⟨⟨hoff, hn⟩, hv⟩ := hw
      rw [overlapS_eq] at hu
      rw [findWrite_some hu (by omega) (by omega) (by omega), hv, hoff, Nat.add_sub_cancel_left]
      exact beq_self_eq_true _
    · cases hw
  · cases h

/-- **The fast check implies `edgeOk2`.** -/
theorem edgeOk2_of_edgeOkF {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p S lim = true) :
    edgeOk2 σ A B p S lim = true := by
  unfold edgeOkF at h
  unfold edgeOk2
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h18, hk⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr fun q hq => ?_, h2⟩, h3⟩,
    List.all_eq_true.mpr fun w hw => wordOk_of_wordOkF hk (List.all_eq_true.mp h4 w hw)⟩, h5⟩, h6⟩,
    h7⟩, h8⟩, h9⟩
  have := List.all_eq_true.mp hk q hq
  simp only [Nat.ble_eq] at h18 this
  simpa using (by omega : 18 ≤ q.1)

/-! ## The target's aliases

No part of `edgeOkF` reads the target's aliases. -/

section
variable {σ : List (Nat × Sym)} {ex : List Nat} {A : Cut} (C : Cut) (x : List (Sym × Nat × Int))

theorem tsub_aliases : ∀ e, tsub σ ex A { C with aliases := x } e = tsub σ ex A C e
  | .lit _ | .var _ | .label _ | .ptr _ _ | .reg _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr
  | .vreg _ _ | .tern _ _ _ _ _ | .ite _ _ _ => rfl
  | .bin op w a b => by
    simp only [tsub, tsub_aliases a, tsub_aliases b]
  | .un op w a => by
    simp only [tsub, tsub_aliases a]

theorem tsubL_aliases : ∀ l, tsubL σ ex A { C with aliases := x } l = tsubL σ ex A C l
  | [] => rfl
  | a :: l => by simp only [tsubL, tsub_aliases, tsubL_aliases l]

theorem tsubW_aliases (k0 : Nat) (e : Sym) :
    tsubW k0 σ A { C with aliases := x } e = tsubW k0 σ A C e := by
  unfold tsubW
  split <;> first | rfl | exact tsub_aliases C x _

end

theorem edgeOkF_aliases {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (x : List (Sym × Nat × Int)) :
    edgeOkF k0 σ A { B with aliases := x } p S lim = edgeOkF k0 σ A B p S lim := by
  have hr : regOk σ [] A.toCut { B.toCut with aliases := x } S = regOk σ [] A.toCut B.toCut S := by
    funext q
    unfold regOk
    rw [tsub_aliases]
  have hv : vregOk σ [] A.toCut { B.toCut with aliases := x } S = vregOk σ [] A.toCut B.toCut S := by
    funext q
    unfold vregOk
    rw [tsubL_aliases]
  have hw : wordOkF k0 σ A.toCut { B.toCut with aliases := x } S = wordOkF k0 σ A.toCut B.toCut S := by
    funext w
    unfold wordOkF
    rw [tsubW_aliases]
    rfl
  unfold edgeOkF
  show (_ && List.all B.regs (regOk σ [] A.toCut { B.toCut with aliases := x } S) &&
    List.all B.vregs (vregOk σ [] A.toCut { B.toCut with aliases := x } S) &&
    List.all B.words (wordOkF k0 σ A.toCut { B.toCut with aliases := x } S) && _ && _ && _ && _ && _) = _
  rw [hr, hv, hw]
  rfl

/-- **A leaf at a cut, by the fast check**: `At2.next` from `edgeOkF`. -/
theorem At2.nextF [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {k0 : Nat} {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF k0 σ A B p S lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf σ (A.envAt k g st.data)) st' rel :=
  hA.next hm hpc (edgeOk2_of_edgeOkF hok) hfr hal hbd hcov hP

/-- **A leaf at a cut whose writes may also reach outer memory** (a born region the target drops):
`At2.nextF` with the bytes covered by the target's dirty ranges, the outer memory or what was not data
memory at the entry. -/
theorem At2.nextFO [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S : SState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {k0 : Nat} {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF k0 σ A B p S lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a ∨ Unm m0 a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf σ (A.envAt k g st.data)) st' rel := by
  have h := hA.nextF (H' := fun g a => H' g a ∨ Out a ∨ Unm m0 a) hm hpc hok hfr hal hbd hcov hP
  refine { h with frame := h.frame.mono fun a ha => ?_ }
  rcases ha with h1 | (h1 | h1 | h1) | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

end

end NativeRustcX64.Sym.Cfg

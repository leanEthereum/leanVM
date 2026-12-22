/-
  LeanVM.Guest.B1.Pcs.PathMergeComplete1

  `pcs_merge`, conversely: the honest values and the loads of its checks before and after the
  window walk.
-/

module

public import LeanVM.Guest.B1.Pcs.PathHonest
public import LeanVM.Guest.B1.Pcs.RecChain
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.B1.Pcs.Walk
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.CoreLemmas

/-!
# The parts of `pcs_merge`, conversely

A path of tie `3 + d` parts from the path before at bit `b = ppB d` of window `i = ppI w d`. Each
part of `pcs_merge` but the window walk is given its honest values, as a function of the value's
place, and the words it loads, as a list (`Loads`): at any valuation that has the values, a load
of the part reads a word of the list and every other statement holds (`BlockIn`).

* `partedVal`, `partedLoads`, **`ppParted_in`**: `pcs_parted`; `partedLoads_held`: the memory
  holds its loads for two positions that part (`partsAt_window`, `partsAt_above`), their windows
  held, on the split tables;
* `ownerVal`, `ownerLoads`, **`ppOwner_in`**: the owner's checks, the owner an earlier path whose
  rest is at most `d`, its range checks on a memory defined below `2^κ` (`rcLow`);
* `partArmOf`, `selVal`, `partTailVal`, `partLoads`, **`ppPart_in`**: the part of window `i` below
  bit `b`, its selector `g^(partArmOf b window)`, where the `shake_part` call holds.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- A load whose pointer and word are known is in a list that has its entry. -/
theorem stmtIn_load_of {L : Loads} {d p : V} {off : ℕ} {pe ve : E} (hp : σ p = pe)
    (hd : σ d = ve) (h : (pe, off, ve) ∈ L) : StmtIn C rd σ L (.atom (.load d p off)) := by
  rw [stmtIn_load, hp, hd]
  exact h

/-! ## Positions that part -/

/-- Positions that part at a level agree above it. -/
theorem partsAt_div_eq {t p q k : ℕ} (h : PartsAt t p q) (hk : t + 1 ≤ k) :
    p / 2 ^ k = q / 2 ^ k := by
  obtain ⟨h1, -, -⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1]

/-- A window shifted is the position shifted, cut to the window. -/
theorem pathWindow_div (q i : ℕ) {k : ℕ} (hk : k ≤ qw) :
    pathWindow q i / 2 ^ k = q / 2 ^ (qw * i + k) % 2 ^ (qw - k) := by
  rw [pathWindow, show (2 : ℕ) ^ qw = 2 ^ k * 2 ^ (qw - k) by rw [← pow_add,
    Nat.add_sub_cancel' hk], Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

/-- **Positions that part at bit `b` of window `i`**: the bit is `1` in the second's window and
`0` in the first's, and the windows agree above it. -/
theorem partsAt_window {q q' i b : ℕ} (hb : b < qw) (h : PartsAt (qw * i + b) q' q) :
    pathWindow q i / 2 ^ b % 2 = 1 ∧ pathWindow q' i / 2 ^ b % 2 = 0 ∧
      pathWindow q' i / 2 ^ (b + 1) = pathWindow q i / 2 ^ (b + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hbit : ∀ x : ℕ, pathWindow x i / 2 ^ b % 2 = x / 2 ^ (qw * i + b) % 2 := fun x ↦ by
    rw [pathWindow_div x i hb.le, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
  refine ⟨by rw [hbit, h3], by rw [hbit, h2], ?_⟩
  rw [pathWindow_div q' i (show b + 1 ≤ qw from hb), pathWindow_div q i (show b + 1 ≤ qw from hb),
    ← Nat.add_assoc, h1]

/-- **Positions that part at bit `b` of window `i` have the windows above it and the cap leaf's
index in common.** -/
theorem partsAt_above {q q' i b w cd j : ℕ} (hb : b < qw) (hq : q < 2 ^ (qw * w + cd))
    (hq' : q' < 2 ^ (qw * w + cd)) (h : PartsAt (qw * i + b) q' q) (hij : i < j) (hjw : j ≤ w) :
    qwVal (qw * w + cd) cd q' j = qwVal (qw * w + cd) cd q j := by
  have hle : qw * i + b + 1 ≤ qw * j := by
    have h1 := Nat.mul_le_mul_left qw (show i + 1 ≤ j from hij)
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  rcases Nat.lt_or_eq_of_le hjw with hlt | rfl
  · rw [qwVal_window cd hlt, qwVal_window cd hlt, pathWindow, pathWindow, partsAt_div_eq h hle]
  · rw [qwVal_capIndex hq', qwVal_capIndex hq, partsAt_div_eq h hle]

/-! ## `pcs_parted` -/

/-- **The honest values of `pcs_parted`**, value `n + o`, of a position `q` that parts from `q'`
at bit `b` of window `i`: the windows above, each twice; the other's window and its place in the
split tables; this one's and its place; the tables' word `g^(the window's bits above b)`, twice. -/
def partedVal (tabs : E) (q q' i above b w cd o : ℕ) : E :=
  if o < 2 * above then gen ^ qwVal (qw * w + cd) cd q (i + 1 + o / 2)
  else if o = 2 * above then gen ^ pathWindow q' i
  else if o = 2 * above + 1 then tabs * gen ^ pathWindow q' i
  else if o = 2 * above + 2 then gen ^ pathWindow q i
  else if o = 2 * above + 3 then tabs * gen ^ pathWindow q i
  else gen ^ (pathWindow q i / 2 ^ (b + 1))

/-- **The words `pcs_parted` loads**: the windows above window `i` through both pointers, the two
windows `i`, and the split tables' word at this position's window and at the other's. -/
def partedLoads (wins owins tabs : E) (q q' i above b w cd : ℕ) : Loads :=
  ((List.range above).flatMap fun t ↦
    [(wins, i + 1 + t, gen ^ qwVal (qw * w + cd) cd q (i + 1 + t)),
      (owins, i + 1 + t, gen ^ qwVal (qw * w + cd) cd q (i + 1 + t))]) ++
  [(owins, i, gen ^ pathWindow q' i), (wins, i, gen ^ pathWindow q i),
    (tabs * gen ^ pathWindow q i, splitTab + splitTabLen + 64 * b,
      gen ^ (pathWindow q i / 2 ^ (b + 1))),
    (tabs * gen ^ pathWindow q' i, splitTab + 64 * b, gen ^ (pathWindow q i / 2 ^ (b + 1)))]

section Parted

variable {tabs : E} {q q' i above b w cd : ℕ}

theorem partedVal_even {t : ℕ} (ht : t < above) :
    partedVal tabs q q' i above b w cd (2 * t) = gen ^ qwVal (qw * w + cd) cd q (i + 1 + t) := by
  rw [partedVal, ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide)]

theorem partedVal_odd {t : ℕ} (ht : t < above) :
    partedVal tabs q q' i above b w cd (2 * t + 1) =
      gen ^ qwVal (qw * w + cd) cd q (i + 1 + t) := by
  rw [partedVal, ite_eq_left (by omega), show (2 * t + 1) / 2 = t by omega]

theorem partedVal_0 : partedVal tabs q q' i above b w cd (2 * above) = gen ^ pathWindow q' i := by
  rw [partedVal, ite_eq_right (by omega), ite_eq_left rfl]

theorem partedVal_1 :
    partedVal tabs q q' i above b w cd (2 * above + 1) = tabs * gen ^ pathWindow q' i := by
  rw [partedVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem partedVal_2 :
    partedVal tabs q q' i above b w cd (2 * above + 2) = gen ^ pathWindow q i := by
  rw [partedVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

theorem partedVal_3 :
    partedVal tabs q q' i above b w cd (2 * above + 3) = tabs * gen ^ pathWindow q i := by
  rw [partedVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

/-- The returned word, `g^(the window's bits above b)`. -/
theorem partedVal_4 :
    partedVal tabs q q' i above b w cd (2 * above + 4) =
      gen ^ (pathWindow q i / 2 ^ (b + 1)) := by
  rw [partedVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem partedVal_5 :
    partedVal tabs q q' i above b w cd (2 * above + 5) =
      gen ^ (pathWindow q i / 2 ^ (b + 1)) := by
  rw [partedVal, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

end Parted

/-- **`pcs_parted` at its honest values**: its loads are `partedLoads`, and its other statements
hold. -/
theorem ppParted_in {owins : V} {wins owinsE tabs : E} {i above b n w cd q q' : ℕ}
    (hwins : σ ppWins = wins) (howins : σ owins = owinsE) (htabs : σ ppTabs = tabs)
    (hσ : ∀ o < 2 * above + 6, σ (.n (n + o)) = partedVal tabs q q' i above b w cd o) :
    BlockIn C rd σ (partedLoads wins owinsE tabs q q' i above b w cd)
      (ppPartedT owins i above b n) := by
  have va : ∀ t < above, σ (.n (n + 2 * t)) = gen ^ qwVal (qw * w + cd) cd q (i + 1 + t) :=
    fun t ht ↦ (hσ (2 * t) (by omega)).trans (partedVal_even ht)
  have vb : ∀ t < above, σ (.n (n + 2 * t + 1)) = gen ^ qwVal (qw * w + cd) cd q (i + 1 + t) :=
    fun t ht ↦ (hσ (2 * t + 1) (by omega)).trans (partedVal_odd ht)
  have v0 : σ (.n (n + 2 * above)) = gen ^ pathWindow q' i :=
    (hσ (2 * above) (by omega)).trans partedVal_0
  have v1 : σ (.n (n + 2 * above + 1)) = tabs * gen ^ pathWindow q' i :=
    (hσ (2 * above + 1) (by omega)).trans partedVal_1
  have v2 : σ (.n (n + 2 * above + 2)) = gen ^ pathWindow q i :=
    (hσ (2 * above + 2) (by omega)).trans partedVal_2
  have v3 : σ (.n (n + 2 * above + 3)) = tabs * gen ^ pathWindow q i :=
    (hσ (2 * above + 3) (by omega)).trans partedVal_3
  have v4 : σ (.n (n + 2 * above + 4)) = gen ^ (pathWindow q i / 2 ^ (b + 1)) :=
    (hσ (2 * above + 4) (by omega)).trans partedVal_4
  have v5 : σ (.n (n + 2 * above + 5)) = gen ^ (pathWindow q i / 2 ^ (b + 1)) :=
    (hσ (2 * above + 5) (by omega)).trans partedVal_5
  unfold ppPartedT partedLoads
  rw [blockIn_append]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · -- the windows above, the cap leaf's index the last
    obtain ⟨_, hl, hs⟩ := List.mem_flatten.mp hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    have ht' := List.mem_range.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact stmtIn_load_of hwins (va t ht')
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, .head _⟩))
    · exact stmtIn_load_of howins (vb t ht')
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, .tail _ (.head _)⟩))
    · exact stmtIn_atom rfl (assertEq_holds ((va t ht').trans (vb t ht').symm))
  · -- the split tables at window `i`
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stmtIn_load_of howins v0 (List.mem_append_right _ (.head _))
    · show σ (.n (n + 2 * above + 1)) = σ ppTabs * σ (.n (n + 2 * above))
      rw [v1, v0, htabs]
    · exact stmtIn_load_of hwins v2 (List.mem_append_right _ (.tail _ (.head _)))
    · show σ (.n (n + 2 * above + 3)) = σ ppTabs * σ (.n (n + 2 * above + 2))
      rw [v3, v2, htabs]
    · exact stmtIn_load_of v3 v4 (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
    · exact stmtIn_load_of v1 v5
        (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact stmtIn_atom rfl (assertEq_holds (v4.trans v5.symm))

/-- **The memory holds `pcs_parted`'s loads**, for a position `q`, its windows held at `wins`,
that parts from the position `q'`, its windows held at `owins`, at bit `b` of window `i`, on the
split tables. -/
theorem partedLoads_held {wins owins tabs : E} {i above b w cd q q' : ℕ} (hia : i + above = w)
    (ha : 1 ≤ above) (hb : b < qw) (hq : q < 2 ^ (qw * w + cd)) (hq' : q' < 2 ^ (qw * w + cd))
    (hparts : PartsAt (qw * i + b) q' q) (hT : SplitTabs rd tabs)
    (hW : WinsHeld rd wins q w cd) (hO : WinsHeld rd owins q' w cd) :
    LoadsHeld rd (partedLoads wins owins tabs q q' i above b w cd) := by
  have hi : i < w := by omega
  have hb6 : b < 6 := hb
  obtain ⟨hbit, hbit', hup⟩ := partsAt_window hb hparts
  have h64 := pathWindow_lt q i
  have h64' := pathWindow_lt q' i
  unfold partedLoads
  rw [loadsHeld_append]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    have ht := List.mem_range.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hW (i + 1 + t) (by omega)
    · show LoadHolds rd owins (i + 1 + t) (gen ^ qwVal (qw * w + cd) cd q (i + 1 + t))
      rw [← partsAt_above hb hq hq' hparts (show i < i + 1 + t by omega) (by omega)]
      exact hO (i + 1 + t) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · show LoadHolds rd owins i (gen ^ pathWindow q' i)
      rw [← qwVal_window cd hi q']
      exact hO i hi.le
    · show LoadHolds rd wins i (gen ^ pathWindow q i)
      rw [← qwVal_window cd hi q]
      exact hW i hi.le
    · show LoadHolds rd (tabs * gen ^ pathWindow q i) (splitTab + splitTabLen + 64 * b)
        (gen ^ (pathWindow q i / 2 ^ (b + 1)))
      rw [loadHolds_mul_gen_pow, Nat.add_comm]
      have h := (hT b hb6 _ h64).2
      rwa [splitHi, ite_eq_right (by omega)] at h
    · show LoadHolds rd (tabs * gen ^ pathWindow q' i) (splitTab + 64 * b)
        (gen ^ (pathWindow q i / 2 ^ (b + 1)))
      rw [loadHolds_mul_gen_pow, Nat.add_comm, ← hup]
      have h := (hT b hb6 _ h64').1
      rwa [splitLo, ite_eq_left hbit'] at h

/-! ## The owner's checks -/

/-- **The honest values of the owner's checks**, value `ppOwner d + k`, `k < 22`, at the `j`-th
path, its owner the `o`-th, whose record holds the windows pointer `owins` and `g^rest`: the hinted
`g^o` and its range check below `g^j`, the owner's record `links · (g^o · g)^PCS_REC`, its rest
and the range check at most `d`, and its windows pointer. -/
noncomputable def ownerVal (rd : Reader) (links owins : E) (j o d rest k : ℕ) : E :=
  match k with
  | 0 => gen ^ o
  | 1 => oqGInv
  | 2 => gen ^ (j - 1)
  | 3 => (rcLow rd o j).1
  | 4 => (rcLow rd o j).2.1
  | 5 => (rcLow rd o j).2.2
  | 6 => gen
  | 7 => gen ^ (o + 1)
  | 8 => gen ^ (2 * (o + 1))
  | 9 => gen ^ (4 * (o + 1))
  | 10 => gen ^ (pcsRec * (o + 1))
  | 11 => pathRecPtr links o
  | 12 => gen ^ d
  | 13 => gen
  | 14 => gen ^ (d + 1)
  | 15 => oqGInv
  | 16 => gen ^ d
  | 17 => gen ^ rest
  | 18 => (rcLow rd rest (d + 1)).1
  | 19 => (rcLow rd rest (d + 1)).2.1
  | 20 => (rcLow rd rest (d + 1)).2.2
  | _ => owins

/-- **The words the owner's checks load** before `pcs_parted`: its record's rest and its windows
pointer. -/
def ownerLoads (links owins : E) (o rest : ℕ) : Loads :=
  [(pathRecPtr links o, recRest, gen ^ rest), (pathRecPtr links o, recWins, owins)]

/-- **The owner's checks at their honest values**: the owner the `o`-th path, `o < j`, its record
holding `g^rest`, `rest ≤ d`. Its loads are `ownerLoads` and `pcs_parted`'s against the owner's
windows, and its other statements hold. -/
theorem ppOwner_in {κ : ℕ} (hκ : 5 ≤ κ) (hlow : LowDef κ rd) {d w cd j o rest q qo : ℕ}
    {links tabs wins owins : E} (hd : d < qw * w) (hw4 : w ≤ 4) (hoj : o < j) (hj : j ≤ 2 ^ κ)
    (hrest : rest ≤ d) (hxi : σ ppXi = gen ^ j) (hlinks : σ ppLinks = links)
    (htabs : σ ppTabs = tabs) (hwins : σ ppWins = wins)
    (hσ : ∀ k < 22, σ (.n (ppOwner d + k)) = ownerVal rd links owins j o d rest k)
    (hσp : ∀ k < 2 * ppAbove d + 6, σ (.n (ppOwner d + 22 + k)) =
      partedVal tabs q qo (ppI w d) (ppAbove d) (ppB d) w cd k) :
    BlockIn C rd σ (ownerLoads links owins o rest ++
        partedLoads wins owins tabs q qo (ppI w d) (ppAbove d) (ppB d) w cd) (ppOwnerT d w) := by
  have hd24 : d < 24 := by rw [qw_eq] at hd; omega
  have h32 : (2 : ℕ) ^ 5 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  have v : ∀ k, k < 22 → σ (.n (ppOwner d + k)) = ownerVal rd links owins j o d rest k := hσ
  have v0 : σ (.n (ppOwner d)) = gen ^ o := v 0 (by decide)
  have v1 : σ (.n (ppOwner d + 1)) = oqGInv := v 1 (by decide)
  have v2 : σ (.n (ppOwner d + 2)) = gen ^ (j - 1) := v 2 (by decide)
  have v6 : σ (.n (ppOwner d + 6)) = gen := v 6 (by decide)
  have v7 : σ (.n (ppOwner d + 7)) = gen ^ (o + 1) := v 7 (by decide)
  have v8 : σ (.n (ppOwner d + 8)) = gen ^ (2 * (o + 1)) := v 8 (by decide)
  have v9 : σ (.n (ppOwner d + 9)) = gen ^ (4 * (o + 1)) := v 9 (by decide)
  have v10 : σ (.n (ppOwner d + 10)) = gen ^ (pcsRec * (o + 1)) := v 10 (by decide)
  have v11 : σ (.n (ppOrec d)) = pathRecPtr links o := v 11 (by decide)
  have v12 : σ (.n (ppOwner d + 12)) = gen ^ d := v 12 (by decide)
  have v13 : σ (.n (ppOwner d + 13)) = gen := v 13 (by decide)
  have v14 : σ (.n (ppOwner d + 14)) = gen ^ (d + 1) := v 14 (by decide)
  have v15 : σ (.n (ppOwner d + 15)) = oqGInv := v 15 (by decide)
  have v16 : σ (.n (ppOwner d + 16)) = gen ^ d := v 16 (by decide)
  have v17 : σ (.n (ppOwner d + 17)) = gen ^ rest := v 17 (by decide)
  have v21 : σ (.n (ppOwner d + 21)) = owins := v 21 (by decide)
  unfold ppOwnerT
  rw [blockIn_append]
  refine ⟨fun s hs ↦ ?_, (ppParted_in hwins v21 htabs hσp).mono fun x hx ↦
    List.mem_append_right _ hx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact v1
  · show σ (.n (ppOwner d + 2)) = σ ppXi * σ (.n (ppOwner d + 1))
    rw [v2, v1, hxi, gen_pow_mul_oqGInv (by omega)]
  · exact rangeCheck_holds hlow hj hoj v0 v2 (v 3 (by decide)) (v 4 (by decide))
      (v 5 (by decide))
  · exact v6.trans word_gen.symm
  · show σ (.n (ppOwner d + 7)) = σ (.n (ppOwner d)) * σ (.n (ppOwner d + 6))
    rw [v7, v0, v6, pow_succ]
  · show σ (.n (ppOwner d + 8)) = σ (.n (ppOwner d + 7)) * σ (.n (ppOwner d + 7))
    rw [v8, v7, ← pow_add, two_mul]
  · show σ (.n (ppOwner d + 9)) = σ (.n (ppOwner d + 8)) * σ (.n (ppOwner d + 8))
    rw [v9, v8, ← pow_add]
    congr 1
    omega
  · show σ (.n (ppOwner d + 10)) = σ (.n (ppOwner d + 9)) * σ (.n (ppOwner d + 9))
    rw [v10, v9, ← pow_add, show pcsRec = 8 from rfl]
    congr 1
    omega
  · show σ (.n (ppOrec d)) = σ ppLinks * σ (.n (ppOwner d + 10))
    rw [v11, v10, hlinks, pathRecPtr]
  · exact v12.trans (word_two_pow (by omega)).symm
  · exact v13.trans word_gen.symm
  · show σ (.n (ppOwner d + 14)) = σ (.n (ppOwner d + 12)) * σ (.n (ppOwner d + 13))
    rw [v14, v12, v13, pow_succ]
  · exact v15
  · show σ (.n (ppOwner d + 16)) = σ (.n (ppOwner d + 14)) * σ (.n (ppOwner d + 15))
    rw [v16, v14, v15, gen_pow_mul_oqGInv (by omega), Nat.add_sub_cancel]
  · exact stmtIn_load_of v11 v17 (List.mem_append_left _ (.head _))
  · exact rangeCheck_holds hlow (n := d + 1) (by omega) (by omega) v17
      (by rw [v16, Nat.add_sub_cancel]) (v 18 (by decide)) (v 19 (by decide)) (v 20 (by decide))
  · exact stmtIn_load_of v11 v21 (List.mem_append_left _ (.tail _ (.head _)))

/-! ## The part -/

/-- The part's arm at bit `b` of the window `nh`: the window's bits below and at `b`, less `2`. -/
def partArmOf (b nh : ℕ) : ℕ := nh % 2 ^ (b + 1) - 2

/-- At a bit `b ≠ 0` that is `1` in the window, the arm is `2^b - 2 + (the bits below b)`. -/
theorem partArmOf_eq {b nh : ℕ} (hb : b ≠ 0) (hbit : nh / 2 ^ b % 2 = 1) :
    nh % 2 ^ (b + 1) = partArmOf b nh + 2 ∧ partArmOf b nh = 2 ^ b - 2 + nh % 2 ^ b := by
  have hmod : nh % 2 ^ (b + 1) = nh % 2 ^ b + 2 ^ b := by
    rw [Nat.mod_pow_succ, hbit, Nat.mul_one]
  have h2le : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hb)
  unfold partArmOf
  omega

/-- **The arm is one of `shake_part`'s**, of `b` levels at the window's bits below `b`. -/
theorem partArmOf_part {b nh : ℕ} (hb : b ≠ 0) (hb6 : b < 6) (hbit : nh / 2 ^ b % 2 = 1) :
    partArmOf b nh < pcsPartArms ∧ partLevels (partArmOf b nh) = b ∧
      partBits (partArmOf b nh) = nh % 2 ^ b := by
  obtain ⟨-, harm⟩ := partArmOf_eq hb hbit
  have hklt : nh % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2le : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hb)
  have h32 : 2 ^ b ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hlv, hbits⟩ := partArm_spec b hb6 (Nat.pos_of_ne_zero hb) _ hklt
  rw [harm]
  refine ⟨?_, hlv, hbits⟩
  show _ < 62
  omega

/-- **The honest values of the part's selector**, value `ppMergeX d w + k`, at bit `b` of the
window `nh`: at the top bit the window less `g^2`; below it the window's bits above `b` squared up
to its multiple of `2^(b + 1)`, the window, its quotient by that multiple, and the quotient less
`g^2`. -/
def selVal (b nh k : ℕ) : E :=
  if b + 1 = qw then
    (if k = 0 then gen ^ nh
    else if k = 1 then oqGInv
    else if k = 2 then gen ^ (nh - 1)
    else if k = 3 then oqGInv
    else gen ^ partArmOf b nh)
  else if k ≤ b then gen ^ (nh / 2 ^ (b + 1) * 2 ^ (k + 1))
  else if k = b + 1 then gen ^ nh
  else if k = b + 2 then gen ^ (nh % 2 ^ (b + 1))
  else if k = b + 3 then oqGInv
  else if k = b + 4 then gen ^ (nh % 2 ^ (b + 1) - 1)
  else if k = b + 5 then oqGInv
  else gen ^ partArmOf b nh

/-- **The honest values after the selector**, value `ppPartV b x + k`, `1 ≤ k`: the range check
of the arm `a` below `g^PCS_PART_ARMS`, past the first window the pointer `top` to the node above
the walked windows, and the part's run. -/
noncomputable def partTailVal (rd : Reader) (a i : ℕ) (top run : E) (k : ℕ) : E :=
  match k with
  | 1 => gen ^ (pcsPartArms - 1)
  | 2 => (rcLow rd a pcsPartArms).1
  | 3 => (rcLow rd a pcsPartArms).2.1
  | 4 => (rcLow rd a pcsPartArms).2.2
  | 5 => if i = 0 then run else pcsTopW
  | 6 => top
  | _ => run

/-- **The words the part loads**: the position's window `i`, and the record's cell `i`, which
holds the part's run. -/
def partLoads (wins rec : E) (i nh : ℕ) (run : E) : Loads := [(wins, i, gen ^ nh), (rec, i, run)]

/-- The selector's value, past the part's first value. -/
theorem ppPartV_add (b x : ℕ) : ppPartV b x = x + ppPartV b 0 := by
  by_cases h : b + 1 = qw
  · simp only [ppPartV, h, ↓reduceIte]
  · simp only [ppPartV, h, ↓reduceIte]
    omega

/-- The selector is `g^(the part's arm)`. -/
theorem selVal_arm (b nh : ℕ) : selVal b nh (ppPartV b 0) = gen ^ partArmOf b nh := by
  by_cases h : b + 1 = qw
  · rw [selVal, ite_eq_left h, ppPartV, ite_eq_left h, ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  · rw [selVal, ite_eq_right h, ppPartV, ite_eq_right h, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The part's run, by its value's place past the selector. -/
theorem partTailVal_run (rd : Reader) (a i : ℕ) (top run : E) :
    partTailVal rd a i top run (5 + if i = 0 then 0 else 2) = run := by
  by_cases hi0 : i = 0
  · rw [ite_eq_left hi0]
    exact ite_eq_left hi0
  · rw [ite_eq_right hi0]
    rfl

theorem shakePartNames_length : shakePartNames.length = pcsPartArms := rfl

/-- **The part at its honest values**, at a bit `b ≠ 0` that is `1` in the position's window
`i`, the window `nh`, where `shake_part`'s arm `partArmOf b nh` holds on the pointer `top` to the
node above the walked windows, returning the run `run`. Its loads are `partLoads`, and its other
statements hold. -/
theorem ppPart_in {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {d w nh : ℕ} {wins rec top run : E}
    (hd : d < qw * w) (hb : ppB d ≠ 0) (h64 : nh < 64) (hbit : nh / 2 ^ ppB d % 2 = 1)
    (hwins : σ ppWins = wins) (hrec : σ ppRec = rec)
    (hup : σ (.n (ppUpper d)) = gen ^ (nh / 2 ^ (ppB d + 1)))
    (hsel : ∀ k ≤ ppPartV (ppB d) 0, σ (.n (ppMergeX d w + k)) = selVal (ppB d) nh k)
    (htail : ∀ k, 1 ≤ k → k ≤ 5 + (if ppI w d = 0 then 0 else 2) →
      σ (.n (ppPartV (ppB d) (ppMergeX d w) + k)) =
        partTailVal rd (partArmOf (ppB d) nh) (ppI w d) top run k)
    (htop : top = pwTop σ ppLeaf (ppMergeK d) (ppI w d))
    (hcall : C (shakePartNames.getD (partArmOf (ppB d) nh) 0) [top] [run]) :
    BlockIn C rd σ (partLoads wins rec (ppI w d) nh run) (ppPartT d w) := by
  obtain ⟨-, -, hbq, -⟩ := tieLevel' hd
  have hbq6 : ppB d < 6 := hbq
  obtain ⟨hmod, -⟩ := partArmOf_eq hb hbit
  obtain ⟨ha62, -, -⟩ := partArmOf_part hb hbq6 hbit
  have h64κ : (2 : ℕ) ^ 6 ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ
  -- the selector, the values after it
  have vsel : σ (.n (ppPartV (ppB d) (ppMergeX d w))) = gen ^ partArmOf (ppB d) nh := by
    rw [ppPartV_add, hsel _ le_rfl, selVal_arm]
  have t : ∀ k, 1 ≤ k → k ≤ 5 → σ (.n (ppPartV (ppB d) (ppMergeX d w) + k)) =
      partTailVal rd (partArmOf (ppB d) nh) (ppI w d) top run k := fun k h1 hk ↦
    htail k h1 (hk.trans (Nat.le_add_right _ _))
  have t1 : σ (.n (ppPartV (ppB d) (ppMergeX d w) + 1)) = gen ^ (pcsPartArms - 1) :=
    t 1 (by decide) (by decide)
  have t6 : ppI w d ≠ 0 → σ (.n (ppPartV (ppB d) (ppMergeX d w) + 6)) = top := fun hi0 ↦
    htail 6 (by decide) (by rw [ite_eq_right hi0]; decide)
  have vrun : σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))) = run := by
    rw [ppRunV, Nat.add_assoc,
      htail _ (Nat.le_trans (by decide : 1 ≤ 5) (Nat.le_add_right 5 _)) le_rfl, partTailVal_run]
  have vtop : σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)) =
      top := by
    by_cases hi0 : ppI w d = 0
    · rw [ite_eq_left hi0, htop, pwTop, ite_eq_left hi0]
    · rw [ite_eq_right hi0]
      exact t6 hi0
  unfold ppPartT
  rw [ite_eq_right hb]
  simp only [blockIn_append]
  refine ⟨⟨⟨?_, fun s hs ↦ ?_⟩, ?_⟩, fun s hs ↦ ?_⟩
  · -- the selector's statements
    by_cases htopb : ppB d + 1 = qw
    · rw [ite_eq_left htopb]
      have s : ∀ k, k ≤ 4 → σ (.n (ppMergeX d w + k)) = selVal (ppB d) nh k := fun k hk ↦
        hsel k (by rw [ppPartV, ite_eq_left htopb]; omega)
      have hnhm : nh % 2 ^ (ppB d + 1) = nh := by
        rw [htopb]
        exact Nat.mod_eq_of_lt h64
      have s0 : σ (.n (ppMergeX d w)) = gen ^ nh :=
        (s 0 (by decide)).trans (by rw [selVal, ite_eq_left htopb, ite_eq_left rfl])
      have s1 : σ (.n (ppMergeX d w + 1)) = oqGInv :=
        (s 1 (by decide)).trans (by
          rw [selVal, ite_eq_left htopb, ite_eq_right (by decide), ite_eq_left rfl])
      have s2 : σ (.n (ppMergeX d w + 2)) = gen ^ (nh - 1) :=
        (s 2 (by decide)).trans (by
          rw [selVal, ite_eq_left htopb, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left rfl])
      have s3 : σ (.n (ppMergeX d w + 3)) = oqGInv :=
        (s 3 (by decide)).trans (by
          rw [selVal, ite_eq_left htopb, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_left rfl])
      have s4 : σ (.n (ppMergeX d w + 4)) = gen ^ partArmOf (ppB d) nh :=
        (s 4 (by decide)).trans (by
          rw [selVal, ite_eq_left htopb, ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_right (by decide), ite_eq_right (by decide)])
      intro st hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact stmtIn_load_of hwins s0 (.head _)
      · exact s1
      · show σ (.n (ppMergeX d w + 2)) = σ (.n (ppMergeX d w)) * σ (.n (ppMergeX d w + 1))
        rw [s2, s0, s1, gen_pow_mul_oqGInv (by omega)]
      · exact s3
      · show σ (.n (ppMergeX d w + 4)) = σ (.n (ppMergeX d w + 2)) * σ (.n (ppMergeX d w + 3))
        rw [s4, s2, s3, gen_pow_mul_oqGInv (by omega)]
        congr 1
        omega
    · rw [ite_eq_right htopb]
      have s : ∀ k, k ≤ ppB d + 6 → σ (.n (ppMergeX d w + k)) = selVal (ppB d) nh k := fun k hk ↦
        hsel k (by rw [ppPartV, ite_eq_right htopb]; omega)
      have sq : ∀ k ≤ ppB d, σ (.n (ppMergeX d w + k)) =
          gen ^ (nh / 2 ^ (ppB d + 1) * 2 ^ (k + 1)) := fun k hk ↦ by
        rw [s k (by omega), selVal, ite_eq_right htopb, ite_eq_left hk]
      have s1 : σ (.n (ppMergeX d w + ppB d + 1)) = gen ^ nh := by
        rw [Nat.add_assoc, s _ (by omega), selVal, ite_eq_right htopb, ite_eq_right (by omega),
          ite_eq_left rfl]
      have s2 : σ (.n (ppMergeX d w + ppB d + 2)) = gen ^ (nh % 2 ^ (ppB d + 1)) := by
        rw [Nat.add_assoc, s _ (by omega), selVal, ite_eq_right htopb, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left rfl]
      have s3 : σ (.n (ppMergeX d w + ppB d + 3)) = oqGInv := by
        rw [Nat.add_assoc, s _ (by omega), selVal, ite_eq_right htopb, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      have s4 : σ (.n (ppMergeX d w + ppB d + 4)) = gen ^ (nh % 2 ^ (ppB d + 1) - 1) := by
        rw [Nat.add_assoc, s _ (by omega), selVal, ite_eq_right htopb, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
      have s5 : σ (.n (ppMergeX d w + ppB d + 5)) = oqGInv := by
        rw [Nat.add_assoc, s _ (by omega), selVal, ite_eq_right htopb, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left rfl]
      have s6 : σ (.n (ppMergeX d w + ppB d + 6)) = gen ^ partArmOf (ppB d) nh := by
        rw [Nat.add_assoc, s _ (by omega), selVal, ite_eq_right htopb, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [blockIn_append]
      refine ⟨⟨fun st hs ↦ ?_, fun st hs ↦ ?_⟩, fun st hs ↦ ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        subst hs
        have q0 : σ (.n (ppMergeX d w)) = gen ^ (nh / 2 ^ (ppB d + 1) * 2) :=
          sq 0 (Nat.zero_le _)
        show σ (.n (ppMergeX d w)) = σ (.n (ppUpper d)) * σ (.n (ppUpper d))
        rw [q0, hup, ← pow_add, Nat.mul_two]
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
        have hk := List.mem_range.mp hk
        show σ (.n (ppMergeX d w + 1 + k)) = σ (.n (ppMergeX d w + k)) * σ (.n (ppMergeX d w + k))
        rw [show ppMergeX d w + 1 + k = ppMergeX d w + (k + 1) by omega, sq (k + 1) hk, sq k hk.le,
          ← pow_add, show (2 : ℕ) ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 from Nat.pow_succ 2 (k + 1),
          ← Nat.mul_assoc, Nat.mul_two]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact stmtIn_load_of hwins s1 (.head _)
        · show σ (.n (ppMergeX d w + ppB d + 1)) =
            σ (.n (ppMergeX d w + ppB d + 2)) * σ (.n (ppMergeX d w + ppB d))
          rw [s1, s2, sq _ le_rfl, ← pow_add, Nat.mod_add_div']
        · exact s3
        · show σ (.n (ppMergeX d w + ppB d + 4)) =
            σ (.n (ppMergeX d w + ppB d + 2)) * σ (.n (ppMergeX d w + ppB d + 3))
          rw [s4, s2, s3, gen_pow_mul_oqGInv (by omega)]
        · exact s5
        · show σ (.n (ppMergeX d w + ppB d + 6)) =
            σ (.n (ppMergeX d w + ppB d + 4)) * σ (.n (ppMergeX d w + ppB d + 5))
          rw [s6, s4, s5, gen_pow_mul_oqGInv (by omega)]
          rfl
  · -- its range check
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact t1.trans (word_two_pow (by decide)).symm
    · exact rangeCheck_holds hlow (n := pcsPartArms) (show 62 ≤ 2 ^ κ by omega) ha62 vsel t1
        (t 2 (by decide) (by decide)) (t 3 (by decide) (by decide)) (t 4 (by decide) (by decide))
  · -- the node above the walked windows
    by_cases hi0 : ppI w d = 0
    · rw [ite_eq_left hi0]
      exact blockIn_nil
    · rw [ite_eq_right hi0]
      have t5 : σ (.n (ppPartV (ppB d) (ppMergeX d w) + 5)) = pcsTopW :=
        (t 5 (by decide) (by decide)).trans (ite_eq_right hi0)
      have t6 := t6 hi0
      intro st hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact t5
      · show σ (.n (ppPartV (ppB d) (ppMergeX d w) + 6)) =
          σ (.n (pwRun (ppMergeK d) (ppI w d - 1))) * σ (.n (ppPartV (ppB d) (ppMergeX d w) + 5))
        rw [t6, t5, htop, pwTop, ite_eq_right hi0, pcsTopW_eq]
  · -- the dispatch and the run's store
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have hlen : partArmOf (ppB d) nh < shakePartNames.length := by
        rw [shakePartNames_length]
        exact ha62
      show ∃ (j : ℕ) (h : j < shakePartNames.length),
        σ (.n (ppPartV (ppB d) (ppMergeX d w))) = ofK (addressOfIndex j) ∧
          C shakePartNames[j]
            ([if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)].map σ)
            ([V.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))].map σ)
      refine ⟨partArmOf (ppB d) nh, hlen, by rw [vsel, gen_pow_eq_ofK], ?_⟩
      rw [← List.getD_eq_getElem shakePartNames 0 hlen]
      show C (shakePartNames.getD (partArmOf (ppB d) nh) 0)
        [σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6))]
        [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))]
      rw [vtop, vrun]
      exact hcall
    · exact stmtIn_load_of hrec vrun (.tail _ (.head _))

end

end LeanVM.Guest.B1.Pcs

/-
  Guest.BytecodeLevel.CompletenessCerts.SoundRow

  The skeleton's atom rows are the old filing's facts: a row the skeleton accepts for an atom
  encodes `locC` of the atom on the value table's cells, and the atom is one `fileB` files.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.Skel
public import Guest.BytecodeLevel.CompletenessCerts.SoundRec
public import Guest.BytecodeLevel.CompletenessCerts.SoundSeg
public import Guest.BytecodeLevel.CellsHold
public import Guest.BytecodeLevel.CplPath

/-!
# Atom rows

The skeleton checks each atom's row (`atomRowOk`) against the core atom on the value table's
cells (`vcell`, the lanes `vlane`), in ranges apart from the skeleton (`rowsOk`), which checks each
row's block. A row of a kind it accepts (`atomRow_rec`):

* encodes `locC loc a` (`SoundRec.RecIs`), for any window cells `loc` giving each value the value
  table's cell;
* is a fact the old walk filed (`fileB`): its cells in the frame (`inFrame`), or on values alone
  in the frame or the next frame's cells (`nxtAtom`), so `locC_holds` (`CellsHold.lean`) applies to it.

The value table holds the certificate's cells (`vcOk_sound`): with `locAll` (every value's cell
from a list, `LocOk` for `(certOf j).locs`, `locAll_ok`), the rows are `locC` on `cellJ`
(`atomRow_cells`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Packed LeanVM.Guest.Check

@[expose] public section

/-- Every value's cell from the list `locs` (by value number). -/
def locAll (locs : List ℕ) : CLoc := ⟨0, 0, 0, locs.zipIdx.map fun p ↦ (p.2, p.1, 0)⟩

/-! ## The packed kinds and cells -/

theorem bits_bits {x o w W : ℕ} (h : o + w ≤ W) : bits (bits x 0 W) o w = bits x o w := by
  rw [bits_eq, bits_eq, bits_eq, Nat.pow_zero, Nat.div_one]
  rw [show W = o + (W - o) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]

theorem kc_eq {k : ℕ} (hk : k < 16) (cs : List ℕ) : kc k cs = k + 16 * packL cs := by
  unfold kc
  rw [show Nat.lor k (Nat.shiftLeft (packL cs) 4) = packL cs <<< 4 ||| k from Nat.lor_comm _ _,
    ← Nat.shiftLeft_add_eq_or_of_lt (show k < 2 ^ 4 from hk), Nat.shiftLeft_eq]
  ring

theorem kc_kind {k : ℕ} (hk : k < 16) (cs : List ℕ) : bits (kc k cs) 0 4 = k := by
  rw [kc_eq hk, bits_eq]; omega

theorem kc_cell {k : ℕ} (hk : k < 16) {cs : List ℕ} (hc : ∀ c ∈ cs, c < 65536) (i : ℕ) :
    bits (kc k cs) (4 + 16 * i) 16 = cs.getD i 0 := by
  rw [kc_eq hk, ← packL_bits cs hc i, bits_eq, bits_eq, pow_add, ← Nat.div_div_eq_div_mul,
    show (k + 16 * packL cs) / 2 ^ 4 = packL cs by omega]

/-- A row whose low `W` bits are kind `k` on cells `cs`. -/
theorem row_kc {row W k : ℕ} {cs : List ℕ} (hk : k < 16) (hc : ∀ c ∈ cs, c < 65536) (h : bits row 0 W = kc k cs) :
    (4 ≤ W → kind row = k) ∧ ∀ i, 4 + 16 * i + 16 ≤ W → bits row (4 + 16 * i) 16 = cs.getD i 0 := by
  refine ⟨fun hW ↦ ?_, fun i hi ↦ ?_⟩
  · rw [kind, ← bits_bits (x := row) (show 0 + 4 ≤ W by omega), h, kc_kind hk]
  · rw [← bits_bits (x := row) hi, h, kc_cell hk hc]

theorem vcell_lt (X : SX) (v : V) : vcell X v < 65536 := bits_lt _ _ _

theorem cellsV_eq (X : SX) (vs : List V) : cellsV X vs = vs.map (vcell X) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => show vcell X v :: cellsV X vs = _; rw [ih]; rfl

theorem cellsL_lanesV (X : SX) (vs : List V) : cellsL (lanesV X vs) = vs.map (vcell X) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    show cellsL (natSeq (vlane X.vc v.idx) fun l ↦ l :: lanesV X vs) = _
    rw [natSeq_eq]
    show natSeq (bits (vlane X.vc v.idx) 0 16) (fun c ↦ c :: cellsL (lanesV X vs)) = _
    rw [natSeq_eq, ih]; rfl

theorem inFr_eq (X : SX) (cs : List ℕ) : inFr X cs = BytecodeLevel.inFrame X.fs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => show (Nat.ble 2 c && Nat.blt c X.fs && inFr X cs) = _; rw [ih]; rfl

theorem cellOkS_eq (X : SX) (c : ℕ) : cellOkS X c = ((Nat.ble 2 c && Nat.blt c X.fs) || X.nx.any (Nat.beq c)) := by
  unfold cellOkS
  congr 1
  induction X.nx with
  | nil => rfl
  | cons d ds ih => show (Nat.beq c d || _) = _; rw [ih]; rfl

theorem cellsOkS_eq (X : SX) (cs : List ℕ) : cellsOkS X cs = cs.all (cellOkS X) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => show (cellOkS X c && cellsOkS X cs) = _; rw [ih]; rfl

theorem consec_cons (c d : ℕ) (ds : List ℕ) : consec c (d :: ds) = (Nat.beq d c && consec (c + 1) ds) := rfl

theorem inFrame_one {n c : ℕ} : BytecodeLevel.inFrame n [c] = (Nat.ble 2 c && Nat.blt c n) := by
  simp [BytecodeLevel.inFrame]

theorem cellOk_eq {X : SX} {loc : CLoc} (hl : ∀ v, loc.cell v = vcell X v) (v : V) :
    BytecodeLevel.cellOkC loc X.fs X.nx v = cellOkS X (vcell X v) := by
  simp only [BytecodeLevel.cellOkC, cellOkS_eq, hl, inFrame_one]

theorem consec_eq : ∀ {c : ℕ} {os : List ℕ}, consec c os = true → os = (List.range os.length).map (c + ·)
  | _, [], _ => rfl
  | c, d :: ds, h => by
    rw [consec_cons, Bool.and_eq_true] at h
    have ih := consec_eq h.2
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, beq_t h.1, Nat.add_zero]
    congr 1
    refine ih.trans (List.map_congr_left fun k _ ↦ ?_)
    simp only [Function.comp, Nat.succ_eq_add_one]
    omega

theorem consec_len : ∀ {c : ℕ} {os : List ℕ}, consec c os = true → (∀ o ∈ os, o < 65536) → os ≠ [] →
    c + os.length ≤ 65536
  | _, [], _, _, h => absurd rfl h
  | c, [d], h, hl, _ => by
    rw [consec_cons, Bool.and_eq_true] at h
    have := hl d List.mem_cons_self
    rw [beq_t h.1] at this
    simp only [List.length_singleton]; omega
  | c, d :: d' :: ds, h, hl, _ => by
    rw [consec_cons, Bool.and_eq_true] at h
    have := consec_len h.2 (fun o ho ↦ hl o (List.mem_cons_of_mem _ ho)) (List.cons_ne_nil _ _)
    simp only [List.length_cons] at this ⊢; omega

theorem inFrame_append (n : ℕ) : ∀ (l m : List ℕ),
    BytecodeLevel.inFrame n (l ++ m) = (BytecodeLevel.inFrame n l && BytecodeLevel.inFrame n m)
  | [], m => by simp [BytecodeLevel.inFrame]
  | c :: l, m => by simp only [List.cons_append, BytecodeLevel.inFrame, inFrame_append n l m, Bool.and_assoc]

theorem packL_lt : ∀ {cs : List ℕ}, (∀ c ∈ cs, c < 65536) → packL cs < 2 ^ (16 * cs.length)
  | [], _ => by simp [packL]
  | c :: cs, h => by
    rw [packL_cons (h c List.mem_cons_self), List.length_cons, show 16 * (cs.length + 1) = 16 + 16 * cs.length by ring,
      pow_add]
    have := packL_lt (fun c hc ↦ h c (List.mem_cons_of_mem _ hc))
    have := h c List.mem_cons_self
    norm_num at this ⊢
    nlinarith

theorem kc_lt {k : ℕ} (hk : k < 16) {cs : List ℕ} (hc : ∀ c ∈ cs, c < 65536) (hl : cs.length ≤ 5) :
    kc k cs < 2 ^ 84 := by
  rw [kc_eq hk]
  have h1 := packL_lt hc
  have h2 : 2 ^ (16 * cs.length) ≤ 2 ^ 80 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem bits_hi {a b o w H : ℕ} (h : o + w ≤ H) : bits (a + 2 ^ H * b) o w = bits a o w := by
  rw [bits_eq, bits_eq, show 2 ^ H * b = 2 ^ o * (2 ^ (H - o) * b) by rw [← mul_assoc, ← pow_add]; congr 2; omega,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos o),
    show 2 ^ (H - o) * b = 2 ^ w * (2 ^ (H - o - w) * b) by rw [← mul_assoc, ← pow_add]; congr 2; omega,
    Nat.add_mul_mod_self_left]

theorem bits_split {a R o w H : ℕ} (ha : a < 2 ^ H) : bits (a + 2 ^ H * R) (H + o) w = bits R o w := by
  rw [bits_eq, bits_eq, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos H),
    Nat.div_eq_of_lt ha, Nat.zero_add]

theorem bits_small {a w : ℕ} (ha : a < 2 ^ w) : bits a 0 w = a := by
  rw [bits_eq, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ha]

/-- A row of kind `k` on cells `cs` and `aux` field `z`. -/
theorem row_aux {row k z : ℕ} {cs : List ℕ} (hk : k < 16) (hc : ∀ c ∈ cs, c < 65536) (hl : cs.length ≤ 5)
    (hz : z < 2 ^ 20) (h : bits row 0 104 = Nat.lor (kc k cs) (Nat.shiftLeft z 84)) :
    bits row 0 84 = kc k cs ∧ aux row = z := by
  have hlt := kc_lt hk hc hl
  rw [show Nat.lor (kc k cs) (Nat.shiftLeft z 84) = kc k cs + 2 ^ 84 * z by
    rw [show Nat.lor (kc k cs) (Nat.shiftLeft z 84) = z <<< 84 ||| kc k cs from Nat.lor_comm _ _,
      ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]; ring] at h
  refine ⟨?_, ?_⟩
  · rw [← bits_bits (x := row) (show 0 + 84 ≤ 104 by norm_num), h, bits_hi (H := 84) (by norm_num), bits_eq, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt]
  · rw [aux, ← bits_bits (x := row) (show 84 + 20 ≤ 104 by norm_num), h, bits_eq,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 84), Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hz]

theorem row_noaux {row k : ℕ} {cs : List ℕ} (hk : k < 16) (hc : ∀ c ∈ cs, c < 65536) (hl : cs.length ≤ 5)
    (h : bits row 0 104 = kc k cs) : bits row 0 84 = kc k cs ∧ aux row = 0 :=
  row_aux hk hc hl (by norm_num) (by rw [h]; simp [Nat.shiftLeft])

/-! ## The rows -/

variable {X : SX} {loc : CLoc}

/-- A row of kind `k` on the cells of `vs`, `rowIs`. -/
theorem rowIs_spec {row k : ℕ} {vs : List V} {fr : Bool} (h : rowIs X row k (vs.map (vcell X)) fr = true) :
    (fr = true → BytecodeLevel.inFrame X.fs (vs.map (vcell X)) = true) ∧ (fr = false → (vs.map (vcell X)).all (cellOkS X) = true) ∧
      bits row 0 104 = kc k (vs.map (vcell X)) := by
  unfold rowIs at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_, beq_t h.2⟩
  · subst hf; rw [← inFr_eq]; exact h.1
  · subst hf; rw [← cellsOkS_eq]; exact h.1

/-- **The walks' row check is `atomRowOk`.** -/
theorem atomRowOkF_eq (row : ℕ) (a : Core.Atom) : atomRowOkF X row a = atomRowOk X row a := by
  cases a with
  | keccak ins outs inOdd outOdd =>
    simp only [atomRowOkF, atomRowOk, kindRowOk, keccakRowOkF, keccakRowOk, Memory.atomUses, cellsL_lanesV,
      List.map_append, listSeq'_eq, natSeq_eq, List.drop_left' (List.length_map ..),
      List.take_left' (List.length_map ..), lenR_eq, inFr_eq, inFrame_append, Bool.and_assoc]
  | _ => rfl

theorem map_lt (vs : List V) : ∀ c ∈ vs.map (vcell X), c < 65536 := by
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact vcell_lt X v

/-- **A row of a kind `rowsOk` accepts for atom `a`** encodes `locC` of the atom on the value table's
cells, and is a fact `fileB` files. Its block is the skeleton's. -/
theorem atomRow_rec (hl : ∀ v, loc.cell v = vcell X v) {row : ℕ} {a : Core.Atom}
    (h : atomRowOk X row a = true) (h0 : kind row ≠ 0) :
    RecIs X.D row (BytecodeLevel.locC loc a) ∧
      (BytecodeLevel.inFrame X.fs (BytecodeLevel.cellsC (BytecodeLevel.locC loc a)) = true ∨ BytecodeLevel.nxtAtom loc X.fs X.nx a = true) := by
  unfold atomRowOk at h
  rw [Bool.or_eq_true, cellsL_lanesV] at h
  rcases h with h | h
  · exact absurd (beq_t h) h0
  have hc := vcell_lt X
  have hl' : loc.cell = vcell X := funext hl
  have hcl : ∀ (vs : List V), ∀ c ∈ vs.map (vcell X), c < 65536 := map_lt
  cases a with
  | const d x =>
    simp only [kindRowOk, constRowOk, Memory.atomUses, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hr := row_kc (k := 1) (W := 84) (by norm_num) (hcl [d]) (beq_t h2)
    rw [cellsOkS_eq] at h1
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true] at h1 hr
    simp only [BytecodeLevel.locC, RecIs, kind, c0, hl]
    refine ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), ?_⟩, .inr ?_⟩
    · rw [beq_t h3]; simp only [limbsOf, Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
    · simp only [BytecodeLevel.nxtAtom, cellOk_eq hl, h1]
  | add d a b | mul d a b =>
    simp only [kindRowOk, Memory.atomUses] at h
    obtain ⟨-, h1, hr⟩ := rowIs_spec h
    have hr := row_kc (W := 104) (by norm_num) (hcl _) hr
    have h1 := h1 rfl
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, c2, hl]
    refine ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num),
      by simpa using hr.2 2 (by norm_num)⟩, .inr ?_⟩
    simp only [BytecodeLevel.nxtAtom, cellOk_eq hl, h1.1, h1.2.1, h1.2.2, Bool.and_self]
  | copy d a | assertEq d a =>
    simp only [kindRowOk, Memory.atomUses] at h
    obtain ⟨-, h1, hr⟩ := rowIs_spec h
    have hr := row_kc (W := 104) (by norm_num) (hcl _) hr
    have h1 := h1 rfl
    simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, hl]
    refine ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num)⟩, .inr ?_⟩
    simp only [BytecodeLevel.nxtAtom, cellOk_eq hl, h1.1, h1.2, Bool.and_self]
  | load d p off =>
    simp only [kindRowOk, loadRowOk, Memory.atomUses, Bool.and_eq_true, Nat.pow_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨h84, hax⟩ := row_aux (by norm_num) (hcl [d, p]) (by simp) (Nat.blt_eq.mp h3) (beq_t h2)
    have hr := row_kc (W := 84) (by norm_num) (hcl _) h84
    rw [inFr_eq] at h1
    simp only [List.map_cons, List.map_nil] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, BytecodeLevel.cellsC, hl]
    exact ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num), hax⟩,
      .inl h1⟩
  | touch d p =>
    simp only [kindRowOk, Memory.atomUses] at h
    obtain ⟨h1, -, hr⟩ := rowIs_spec (vs := [d, p]) h
    obtain ⟨h84, hax⟩ := row_noaux (by norm_num) (hcl [d, p]) (by simp) hr
    have hr := row_kc (W := 84) (by norm_num) (hcl _) h84
    have h1 := h1 rfl
    simp only [List.map_cons, List.map_nil] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, BytecodeLevel.cellsC, hl]
    exact ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num), hax⟩,
      .inl h1⟩
  | assertNe x i p =>
    simp only [kindRowOk, Memory.atomUses] at h
    obtain ⟨h1, -, hr⟩ := rowIs_spec h
    have hr := row_kc (W := 104) (by norm_num) (hcl _) hr
    have h1 := h1 rfl
    simp only [List.map_cons, List.map_nil] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, c2, BytecodeLevel.cellsC, hl]
    exact ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num),
      by simpa using hr.2 2 (by norm_num)⟩, .inl h1⟩
  | rangeCheck x y t1 t2 k =>
    simp only [kindRowOk, Memory.atomUses, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
      List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Bool.and_eq_true] at h
    obtain ⟨h1, -, hr⟩ := rowIs_spec (vs := [x, y, t1, t2, k]) h.2
    have hr := row_kc (W := 104) (by norm_num) (hcl _) hr
    have h1 := h1 rfl
    simp only [List.map_cons, List.map_nil] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, c2, c3, c4, BytecodeLevel.cellsC, hl]
    exact ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num),
      by simpa using hr.2 2 (by norm_num), by simpa using hr.2 3 (by norm_num), by simpa using hr.2 4 (by norm_num)⟩,
      .inl h1⟩
  | assertInK x y =>
    simp only [kindRowOk, Memory.atomUses] at h
    obtain ⟨h1, -, hr⟩ := rowIs_spec h
    have hr := row_kc (W := 104) (by norm_num) (hcl _) hr
    have h1 := h1 rfl
    simp only [List.map_cons, List.map_nil] at hr h1
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, BytecodeLevel.cellsC, hl]
    exact ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using hr.2 1 (by norm_num)⟩, .inl h1⟩
  | keccak ins outs inOdd outOdd =>
    simp only [kindRowOk, keccakRowOk, Memory.atomUses, List.map_append, listSeq'_eq, natSeq_eq, Bool.and_eq_true,
      List.drop_left' (List.length_map ..), List.take_left' (List.length_map ..)] at h
    obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := h
    rw [inFr_eq, inFrame_append, Bool.and_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    have hos := hcl outs
    have hfl : (bif inOdd then 1 else 0) + (bif outOdd then 2 else 0) < 65536 := by
      cases inOdd <;> cases outOdd <;> decide
    by_cases hne : outs = []
    · subst hne
      simp only [List.map_nil, List.headD_nil, List.length_nil] at h4
      have hr := row_kc (W := 84) (by norm_num) (cs := [0, (bif inOdd then 1 else 0) + (bif outOdd then 2 else 0), 0])
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro c (rfl | rfl | rfl) <;> omega) (beq_t h4)
      simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, c2, BytecodeLevel.cellsC, List.map_nil, List.append_nil]
      refine ⟨⟨hr.1 (by norm_num), by simpa using hr.2 2 (by norm_num), by simpa using hr.2 1 (by norm_num),
        fun k hk ↦ ?_⟩, .inl ?_⟩
      · rw [beq_t h5, packL_bits _ (hcl ins), hl']
      · rw [hl']; exact h1
    have hlen := consec_len h3 hos (by simpa using hne)
    have hh : 2 ≤ (outs.map (vcell X)).headD 0 := by
      cases outs with
      | nil => exact absurd rfl hne
      | cons o os =>
        simp only [List.map_cons, BytecodeLevel.inFrame, Bool.and_eq_true, Nat.ble_eq] at h2
        exact h2.1.1
    have hl1 : 1 ≤ (outs.map (vcell X)).length := by
      cases outs with
      | nil => exact absurd rfl hne
      | cons o os => simp
    have hr := row_kc (W := 84) (by norm_num)
      (cs := [(outs.map (vcell X)).headD 0, (bif inOdd then 1 else 0) + (bif outOdd then 2 else 0), (outs.map (vcell X)).length])
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro c (rfl | rfl | rfl) <;> omega) (beq_t h4)
    simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, c2, BytecodeLevel.cellsC]
    rw [hl']
    refine ⟨⟨hr.1 (by norm_num), ?_, by simpa using hr.2 1 (by norm_num), fun k hk ↦ ?_⟩, .inl ?_⟩
    · have e0 := hr.2 0 (by norm_num)
      have e2 := hr.2 2 (by norm_num)
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero] at e0 e2
      rw [show 4 + 16 * 2 = 36 by norm_num] at e2
      rw [show 4 = 4 + 16 * 0 by norm_num, e0, e2]
      exact consec_eq h3
    · rw [beq_t h5, packL_bits _ (hcl ins)]
    · rw [inFrame_append, Bool.and_eq_true]
      exact ⟨h1, h2⟩
  | frameAddr p run =>
    cases run with
    | nil => simp [kindRowOk] at h
    | cons r rs =>
      simp only [kindRowOk, Memory.atomUses, List.map_cons, List.take_succ_cons, List.take_zero] at h
      obtain ⟨h1, -, hr⟩ := rowIs_spec (vs := [p, r]) h
      have hr := row_kc (W := 104) (by norm_num) (hcl _) hr
      have h1 := h1 rfl
      simp only [List.map_cons, List.map_nil] at hr h1
      simp only [BytecodeLevel.locC, RecIs, kind, c0, c1, BytecodeLevel.cellsC, hl, List.map_cons, List.head?_cons, List.take_succ_cons,
        List.take_zero, Option.some.injEq]
      exact ⟨⟨hr.1 (by norm_num), by simpa using hr.2 0 (by norm_num), by simpa using (hr.2 1 (by norm_num)).symm⟩, .inl h1⟩
  | hint v => simp [kindRowOk] at h
/-! ## The value table -/

theorem nthR_eq : ∀ (bs : List ℕ) (i : ℕ), nthR bs i = bs.getD i 0
  | [], _ => rfl
  | b :: bs, i => by
    show (bif Nat.beq i 0 then b else nthR bs (Nat.sub i 1)) = _
    cases i with
    | zero => rfl
    | succ i => rw [show Nat.beq (i + 1) 0 = false from rfl, Bool.cond_false, nthR_eq bs]; rfl

theorem nthG_eq : ∀ (gs : List (List ℕ)) (i : ℕ), nthG gs i = gs.getD i []
  | [], _ => rfl
  | g :: gs, i => by
    show (bif Nat.beq i 0 then g else nthG gs (Nat.sub i 1)) = _
    cases i with
    | zero => rfl
    | succ i => rw [show Nat.beq (i + 1) 0 = false from rfl, Bool.cond_false, nthG_eq gs]; rfl

theorem land_mod (x : ℕ) (k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := by
  show x &&& (2 ^ k - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem land31 (x : ℕ) : Nat.land x 31 = x % 32 := land_mod x 5

theorem land127 (x : ℕ) : Nat.land x 127 = x % 128 := land_mod x 7

theorem land32 (x : ℕ) : Nat.land x 4294967295 = x % 2 ^ 32 := land_mod x 32

theorem vlane_cell (vc : List (List ℕ)) (u : ℕ) :
    bits (vlane vc u) 0 16 = bits ((vc.getD (u / 4096) []).getD (u / 128 % 32) 0) (32 * (u % 128)) 16 := by
  unfold vlane
  simp only [natSeq_eq, Nat.mul_eq, shr, land31, land127, nthG_eq, nthR_eq, Nat.div_div_eq_div_mul]
  rw [bits_eq, bits_eq, bits_eq, Nat.pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
  norm_num

theorem bits_mod32 (cur : ℕ) : bits (cur % 2 ^ 32) 0 16 = bits cur 0 16 := by
  rw [bits_eq, bits_eq, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]

/-- `bits` of a lane's low half, the lanes of `32` bits from `cur`. -/
theorem vcBlk_spec : ∀ (k cur : ℕ) (ls : List ℕ) (s : ℕ) (r : List ℕ × ℕ), vcBlk k cur ls s = some r →
    (∀ t < k, bits cur (32 * t) 16 = ls.getD t 0) ∧ r.1 = ls.drop k
  | 0, cur, ls, s, r, h => by
    have : vcBlk 0 cur ls s = bif Nat.beq cur 0 then some (ls, s) else none := rfl
    rw [this] at h
    obtain ⟨-, rfl⟩ := cond_sn h
    exact ⟨fun t ht ↦ absurd ht (Nat.not_lt_zero _), rfl⟩
  | k + 1, cur, ls, s, r, h => by
    have e : vcBlk (k + 1) cur ls s = natSeq (Nat.land cur 4294967295) fun l ↦
        natSeq (bits l 16 16) fun sd ↦
        List.rec (motive := fun _ ↦ Option (List ℕ × ℕ)) (bif Nat.beq l 0 then vcBlk k (Nat.shiftRight cur 32) [] s else none)
          (fun c ls' _ ↦ bif Nat.beq (bits l 0 16) c && (Nat.beq sd 0 || Nat.beq sd (Nat.add s 1)) then
            vcBlk k (Nat.shiftRight cur 32) ls' (bif Nat.beq sd 0 then s else Nat.add s 1) else none) ls := rfl
    rw [e] at h
    simp only [natSeq_eq, land32] at h
    have hshift : ∀ t, bits (Nat.shiftRight cur 32) (32 * t) 16 = bits cur (32 * (t + 1)) 16 := fun t ↦ by
      rw [bits_eq, bits_eq, shr, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring
    cases ls with
    | nil =>
      simp only at h
      rcases cond_some h with ⟨h0, h⟩ | ⟨-, h⟩
      swap
      · cases h
      obtain ⟨ih1, ih2⟩ := vcBlk_spec k _ [] s r h
      refine ⟨fun t ht ↦ ?_, by simpa using ih2⟩
      cases t with
      | zero => rw [Nat.mul_zero, ← bits_mod32, beq_t h0]; simp [bits_eq]
      | succ t => rw [← hshift, ih1 t (by omega)]; simp
    | cons c ls =>
      simp only at h
      rcases cond_some h with ⟨h0, h⟩ | ⟨-, h⟩
      swap
      · cases h
      obtain ⟨ih1, ih2⟩ := vcBlk_spec k _ ls _ r h
      simp only [Bool.and_eq_true] at h0
      refine ⟨fun t ht ↦ ?_, by simpa using ih2⟩
      cases t with
      | zero => rw [Nat.mul_zero, ← bits_mod32, beq_t h0.1]; rfl
      | succ t => rw [← hshift, ih1 t (by omega)]; rfl

theorem vcGrp_spec : ∀ (bs ls : List ℕ) (s : ℕ) (r : List ℕ × ℕ), vcGrp bs ls s = some r →
    (∀ bi < bs.length, ∀ t < 128, bits (bs.getD bi 0) (32 * t) 16 = ls.getD (128 * bi + t) 0) ∧
      r.1 = ls.drop (128 * bs.length)
  | [], ls, s, r, h => by
    obtain rfl := Option.some.inj h
    exact ⟨fun bi hb ↦ absurd hb (Nat.not_lt_zero _), by simp⟩
  | b :: bs, ls, s, r, h => by
    obtain ⟨x, hx, h⟩ := Local.bindO_eq_some h
    obtain ⟨h1, h2⟩ := vcBlk_spec 128 b ls s x hx
    obtain ⟨ih1, ih2⟩ := vcGrp_spec bs x.1 x.2 r h
    refine ⟨fun bi hb t ht ↦ ?_, ?_⟩
    · cases bi with
      | zero => simpa using h1 t ht
      | succ bi =>
        rw [List.getD_cons_succ, ih1 bi (by simpa using hb) t ht, h2, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_drop, show 128 + (128 * bi + t) = 128 * (bi + 1) + t by ring]
    · rw [ih2, h2, List.drop_drop, List.length_cons, show 128 + 128 * bs.length = 128 * (bs.length + 1) by ring]

/-- The value table's check from the cells `ls`, the selectors numbered `s`. -/
theorem vcOk_aux : ∀ (vc : List (List ℕ)) (ls : List ℕ) (s : ℕ),
    List.rec (motive := fun _ ↦ List ℕ → ℕ → Bool) (fun ls _ ↦ ls.isEmpty)
      (fun g gs r ls s ↦ (gs.isEmpty || Nat.beq g.length 32) && Nat.ble g.length 32 &&
        Option.rec (motive := fun _ ↦ Bool) false (fun x ↦ r x.1 x.2) (vcGrp g ls s)) vc ls s = true →
    ∀ u, bits ((vc.getD (u / 4096) []).getD (u / 128 % 32) 0) (32 * (u % 128)) 16 = ls.getD u 0
  | [], ls, _, h, u => by
    simp only [List.isEmpty_iff] at h
    subst h; simp [bits_eq]
  | g :: gs, ls, s, h, u => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Nat.ble_eq] at h
    obtain ⟨⟨hg, hg32⟩, h⟩ := h
    cases hv : vcGrp g ls s with
    | none => rw [hv] at h; cases h
    | some x =>
      rw [hv] at h
      have ih := vcOk_aux gs x.1 x.2 h
      obtain ⟨h1, h2⟩ := vcGrp_spec g ls s x hv
      have hend : gs = [] → ls.length ≤ 128 * g.length := fun e ↦ by
        subst e
        have : x.1 = [] := by simpa [List.isEmpty_iff] using h
        rw [h2, List.drop_eq_nil_iff] at this
        exact this
      by_cases hu : u < 4096
      · rw [show u / 4096 = 0 by omega, List.getD_cons_zero]
        by_cases hb : u / 128 % 32 < g.length
        · rw [h1 _ hb _ (Nat.mod_lt _ (by norm_num)), show 128 * (u / 128 % 32) + u % 128 = u by omega]
        · rw [List.getD_eq_getElem?_getD (l := g), List.getElem?_eq_none (by omega)]
          simp only [Option.getD_none]
          rw [show bits 0 (32 * (u % 128)) 16 = 0 by simp [bits_eq]]
          rcases hg with hg | hg
          · have := hend hg
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          · exact absurd (beq_t hg) (by omega)
      · rw [show u / 4096 = (u - 4096) / 4096 + 1 by omega, List.getD_cons_succ,
          show u / 128 % 32 = (u - 4096) / 128 % 32 by omega, show u % 128 = (u - 4096) % 128 by omega, ih, h2]
        rcases hg with hg | hg
        · have := hend hg
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        · rw [beq_t hg, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            show 128 * 32 + (u - 4096) = u by omega]

/-- **The value table holds the cells `locs`**: each value's lane's cell is its entry. -/
theorem vcOk_sound {vc : List (List ℕ)} {locs : List ℕ} (h : vcOk vc locs = true) (u : ℕ) :
    bits (vlane vc u) 0 16 = locs.getD u 0 := by
  rw [vlane_cell]
  exact vcOk_aux vc locs 0 h u

/-! ## Selector indices -/

/-- Value `u`'s selector index, from the value table's groups. -/
def selOf (vc : List (List ℕ)) (u : ℕ) : ℕ :=
  bits ((vc.getD (u / 4096) []).getD (u / 128 % 32) 0) (32 * (u % 128) + 16) 16

theorem bits_hi16 (x o : ℕ) : bits (bits x o 32) 16 16 = bits x (o + 16) 16 := by
  rw [bits_eq, bits_eq, bits_eq, show (2 : ℕ) ^ 32 = 2 ^ 16 * 2 ^ 16 by norm_num, Nat.mod_mul_right_div_self,
    Nat.mod_mod, Nat.div_div_eq_div_mul, ← pow_add]

theorem vlane_sel (vc : List (List ℕ)) (u : ℕ) : bits (vlane vc u) 16 16 = selOf vc u := by
  unfold vlane selOf
  simp only [natSeq_eq, Nat.mul_eq, shr, land31, land127, nthG_eq, nthR_eq, Nat.div_div_eq_div_mul]
  rw [bits_hi16]
  norm_num

/-- `vcBlk` numbers a block's selector indices from `s`: each nonzero one past `s`, within the count
after, and past every earlier lane's. -/
theorem vcBlk_sel : ∀ (k cur : ℕ) (ls : List ℕ) (s : ℕ) (r : List ℕ × ℕ), vcBlk k cur ls s = some r →
    s ≤ r.2 ∧ (∀ t < k, bits cur (32 * t + 16) 16 ≠ 0 → s < bits cur (32 * t + 16) 16 ∧ bits cur (32 * t + 16) 16 ≤ r.2) ∧
    ∀ t t', t < t' → t' < k → bits cur (32 * t' + 16) 16 ≠ 0 → bits cur (32 * t + 16) 16 < bits cur (32 * t' + 16) 16
  | 0, cur, ls, s, r, h => by
    have : vcBlk 0 cur ls s = bif Nat.beq cur 0 then some (ls, s) else none := rfl
    rw [this] at h
    obtain ⟨-, rfl⟩ := cond_sn h
    exact ⟨le_rfl, fun t ht ↦ absurd ht (Nat.not_lt_zero _), fun t t' _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
  | k + 1, cur, ls, s, r, h => by
    have e : vcBlk (k + 1) cur ls s = natSeq (Nat.land cur 4294967295) fun l ↦
        natSeq (bits l 16 16) fun sd ↦
        List.rec (motive := fun _ ↦ Option (List ℕ × ℕ)) (bif Nat.beq l 0 then vcBlk k (Nat.shiftRight cur 32) [] s else none)
          (fun c ls' _ ↦ bif Nat.beq (bits l 0 16) c && (Nat.beq sd 0 || Nat.beq sd (Nat.add s 1)) then
            vcBlk k (Nat.shiftRight cur 32) ls' (bif Nat.beq sd 0 then s else Nat.add s 1) else none) ls := rfl
    rw [e] at h
    simp only [natSeq_eq, land32] at h
    have hshift : ∀ t, bits (Nat.shiftRight cur 32) (32 * t + 16) 16 = bits cur (32 * (t + 1) + 16) 16 := fun t ↦ by
      rw [bits_eq, bits_eq, shr, Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring
    have h0 : bits (cur % 2 ^ 32) 16 16 = bits cur (32 * 0 + 16) 16 := by
      rw [show cur % 2 ^ 32 = bits cur 0 32 by rw [bits_eq, Nat.pow_zero, Nat.div_one], bits_hi16]
    -- the first lane's index `sd`, then the rest from `s'`
    obtain ⟨s', hs', hsd, hrec⟩ : ∃ s', (s' = s ∨ s' = s + 1) ∧
        (bits cur (32 * 0 + 16) 16 ≠ 0 → bits cur (32 * 0 + 16) 16 = s + 1 ∧ s' = s + 1) ∧
        vcBlk k (Nat.shiftRight cur 32) (ls.drop 1) s' = some r := by
      cases ls with
      | nil =>
        rcases cond_some h with ⟨hl, h⟩ | ⟨-, h⟩
        · refine ⟨s, .inl rfl, fun hn ↦ absurd ?_ hn, h⟩
          rw [← h0, beq_t hl]; simp [bits_eq]
        · cases h
      | cons c ls =>
        rcases cond_some h with ⟨hl, h⟩ | ⟨-, h⟩
        · simp only [Bool.and_eq_true, Bool.or_eq_true] at hl
          rw [h0] at hl h
          cases hz : Nat.beq (bits cur (32 * 0 + 16) 16) 0
          · rw [hz, Bool.cond_false] at h
            have hz' : bits cur (32 * 0 + 16) 16 ≠ 0 := fun e ↦ by rw [e] at hz; cases hz
            rcases hl.2 with h1 | h1
            · exact absurd (beq_t h1) hz'
            · exact ⟨s + 1, .inr rfl, fun _ ↦ ⟨beq_t h1, rfl⟩, h⟩
          · rw [hz, Bool.cond_true] at h
            exact ⟨s, .inl rfl, fun hn ↦ absurd (beq_t hz) hn, h⟩
        · cases h
    obtain ⟨ih0, ih1, ih2⟩ := vcBlk_sel k _ _ s' r hrec
    have hss : s ≤ s' := by omega
    refine ⟨by omega, fun t ht hn ↦ ?_, fun t t' htt ht' hn ↦ ?_⟩
    · cases t with
      | zero => obtain ⟨e1, e2⟩ := hsd hn; omega
      | succ t =>
        rw [← hshift] at hn ⊢
        have := ih1 t (by omega) hn; omega
    · obtain ⟨t', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
      rw [← hshift] at hn ⊢
      cases t with
      | zero =>
        have := ih1 t' (by omega) hn
        by_cases h0' : bits cur (32 * 0 + 16) 16 = 0
        · omega
        · obtain ⟨e1, e2⟩ := hsd h0'; omega
      | succ t => rw [← hshift]; exact ih2 t t' (by omega) (by omega) hn

/-- The selector index of lane `v` of a group's blocks. -/
def selG (bs : List ℕ) (v : ℕ) : ℕ := bits (bs.getD (v / 128) 0) (32 * (v % 128) + 16) 16

theorem vcGrp_sel : ∀ (bs ls : List ℕ) (s : ℕ) (r : List ℕ × ℕ), vcGrp bs ls s = some r →
    s ≤ r.2 ∧ (∀ v < 128 * bs.length, selG bs v ≠ 0 → s < selG bs v ∧ selG bs v ≤ r.2) ∧
      ∀ v v', v < v' → v' < 128 * bs.length → selG bs v' ≠ 0 → selG bs v < selG bs v'
  | [], ls, s, r, h => by
    obtain rfl := Option.some.inj h
    exact ⟨le_rfl, fun v hv ↦ by simp at hv, fun v v' _ hv ↦ by simp at hv⟩
  | b :: bs, ls, s, r, h => by
    obtain ⟨x, hx, h⟩ := Local.bindO_eq_some h
    obtain ⟨b0, b1, b2⟩ := vcBlk_sel 128 b ls s x hx
    obtain ⟨ih0, ih1, ih2⟩ := vcGrp_sel bs x.1 x.2 r h
    have hlo : ∀ v < 128, selG (b :: bs) v = bits b (32 * v + 16) 16 := fun v hv ↦ by
      simp only [selG, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv, List.getD_cons_zero]
    have hhi : ∀ v, 128 ≤ v → selG (b :: bs) v = selG bs (v - 128) := fun v hv ↦ by
      simp only [selG]
      rw [show v / 128 = (v - 128) / 128 + 1 by omega, List.getD_cons_succ, show v % 128 = (v - 128) % 128 by omega]
    simp only [List.length_cons] at *
    refine ⟨by omega, fun v hv hn ↦ ?_, fun v v' hvv hv' hn ↦ ?_⟩
    · by_cases hv1 : v < 128
      · rw [hlo v hv1] at hn ⊢; have := b1 v hv1 hn; omega
      · rw [hhi v (by omega)] at hn ⊢; have := ih1 (v - 128) (by omega) hn; omega
    · by_cases hv1 : v' < 128
      · rw [hlo v' hv1] at hn ⊢; rw [hlo v (by omega)]; exact b2 v v' hvv hv1 hn
      · rw [hhi v' (by omega)] at hn ⊢
        have := ih1 (v' - 128) (by omega) hn
        by_cases hv2 : v < 128
        · rw [hlo v hv2]
          by_cases hz : bits b (32 * v + 16) 16 = 0
          · omega
          · have := b1 v hv2 hz; omega
        · rw [hhi v (by omega)]; exact ih2 _ _ (by omega) (by omega) hn

theorem vcOk_sel_aux : ∀ (vc : List (List ℕ)) (ls : List ℕ) (s : ℕ),
    List.rec (motive := fun _ ↦ List ℕ → ℕ → Bool) (fun ls _ ↦ ls.isEmpty)
      (fun g gs r ls s ↦ (gs.isEmpty || Nat.beq g.length 32) && Nat.ble g.length 32 &&
        Option.rec (motive := fun _ ↦ Bool) false (fun x ↦ r x.1 x.2) (vcGrp g ls s)) vc ls s = true →
    (∀ u, selOf vc u ≠ 0 → s < selOf vc u) ∧ ∀ u u', u < u' → selOf vc u' ≠ 0 → selOf vc u < selOf vc u'
  | [], _, _, _ => ⟨fun u hu ↦ absurd (by simp [selOf, bits_eq]) hu, fun u u' _ hu ↦ absurd (by simp [selOf, bits_eq]) hu⟩
  | g :: gs, ls, s, h => by
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, Nat.ble_eq] at h
    obtain ⟨⟨hg, hg32⟩, h⟩ := h
    cases hv : vcGrp g ls s with
    | none => rw [hv] at h; cases h
    | some x =>
      rw [hv] at h
      obtain ⟨ih1, ih2⟩ := vcOk_sel_aux gs x.1 x.2 h
      obtain ⟨g0, g1, g2⟩ := vcGrp_sel g ls s x hv
      have hlo : ∀ u < 4096, selOf (g :: gs) u = selG g u := fun u hu ↦ by
        simp only [selOf, selG, show u / 4096 = 0 by omega, List.getD_cons_zero, show u / 128 % 32 = u / 128 by omega]
      have hhi : ∀ u, 4096 ≤ u → selOf (g :: gs) u = selOf gs (u - 4096) := fun u hu ↦ by
        simp only [selOf]
        rw [show u / 4096 = (u - 4096) / 4096 + 1 by omega, List.getD_cons_succ,
          show u / 128 % 32 = (u - 4096) / 128 % 32 by omega, show u % 128 = (u - 4096) % 128 by omega]
      -- past the group's blocks, no index
      have hout : ∀ u < 4096, 128 * g.length ≤ u → selG g u = 0 := fun u _ hu ↦ by
        simp only [selG]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        simp [bits_eq]
      have hrest : gs = [] → ∀ u, selOf gs u = 0 := fun e u ↦ by subst e; simp [selOf, bits_eq]
      refine ⟨fun u hu ↦ ?_, fun u u' huu hu' ↦ ?_⟩
      · by_cases h1 : u < 4096
        · rw [hlo u h1] at hu ⊢
          by_cases h2 : u < 128 * g.length
          · exact (g1 u h2 hu).1
          · exact absurd (hout u h1 (by omega)) hu
        · rw [hhi u (by omega)] at hu ⊢; have := ih1 _ hu; omega
      · by_cases h1 : u' < 4096
        · rw [hlo u' h1] at hu' ⊢; rw [hlo u (by omega)]
          by_cases h2 : u' < 128 * g.length
          · exact g2 u u' huu h2 hu'
          · exact absurd (hout u' h1 (by omega)) hu'
        · rw [hhi u' (by omega)] at hu' ⊢
          have := ih1 _ hu'
          by_cases h2 : u < 4096
          · rw [hlo u h2]
            by_cases h3 : u < 128 * g.length
            · by_cases hz : selG g u = 0
              · omega
              · have := g1 u h3 hz; omega
            · rw [hout u h2 (by omega)]; omega
          · rw [hhi u (by omega)]; exact ih2 _ _ (by omega) hu'

/-- **Selector indices are unique**: values sharing a nonzero one are one. -/
theorem vcOk_sel_inj {vc : List (List ℕ)} {locs : List ℕ} (h : vcOk vc locs = true) {u u' : ℕ}
    (he : bits (vlane vc u) 16 16 = bits (vlane vc u') 16 16) (h0 : bits (vlane vc u) 16 16 ≠ 0) : u = u' := by
  rw [vlane_sel] at he h0
  rw [vlane_sel] at he
  obtain ⟨-, h2⟩ := vcOk_sel_aux vc locs 0 h
  rcases lt_trichotomy u u' with hl | rfl | hl
  · have := h2 u u' hl (he ▸ h0); omega
  · rfl
  · have := h2 u' u hl h0; omega

/-! ## Every value's cell -/

theorem insC_zipIdx (v : ℕ) : ∀ (l : List ℕ) (k : ℕ),
    BytecodeLevel.insC v ((l.zipIdx k).map fun p ↦ (p.2, p.1, 0)) = if k ≤ v then l[v - k]? else none
  | [], k => by simp [BytecodeLevel.insC]
  | a :: l, k => by
    show (bif Nat.beq k v then some a else BytecodeLevel.insC v ((l.zipIdx (k + 1)).map fun p ↦ (p.2, p.1, 0))) = _
    rw [insC_zipIdx v l (k + 1)]
    cases hb : Nat.beq k v
    · have := beq_f hb
      simp only [Bool.cond_false]
      by_cases h : k + 1 ≤ v
      · have h' : k ≤ v := by omega
        simp only [h, h', ↓reduceIte]
        rw [show v - k = (v - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      · have h' : ¬ k ≤ v := by omega
        simp only [h, h', ↓reduceIte]
    · obtain rfl := beq_t hb
      simp

theorem locAll_cell (locs : List ℕ) (v : V) : (locAll locs).cell v = locs.getD v.idx 0 := by
  unfold CLoc.cell CLoc.get? locAll
  simp only [Nat.add_eq]
  rw [show (Nat.blt v.idx (0 + 0)) = false from rfl]
  simp only [Bool.and_false, Bool.cond_false]
  rw [insC_zipIdx v.idx locs 0]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD]

/-- **Every value's cell from the certificate**: `LocOk`. -/
theorem locAll_ok (j : ℕ) : BytecodeLevel.LocOk j (locAll (certOf j).locs) := by
  intro v c h
  have := locAll_cell (certOf j).locs v
  unfold CLoc.cell at this
  rw [h, Option.getD_some] at this
  rw [BytecodeLevel.cellJ, ← this]

/-- **A row of a kind `rowsOk` accepts is the old filing's fact on the certificate's cells**:
`locC` on every value's cell (`locAll`, `LocOk` by `locAll_ok`), when the value table holds them. -/
theorem atomRow_cells {X : SX} {locs : List ℕ} (hv : vcOk X.vc locs = true) {row : ℕ} {a : Core.Atom}
    (h : atomRowOk X row a = true) (h0 : kind row ≠ 0) :
    RecIs X.D row (BytecodeLevel.locC (locAll locs) a) ∧
      (BytecodeLevel.inFrame X.fs (BytecodeLevel.cellsC (BytecodeLevel.locC (locAll locs) a)) = true ∨
        BytecodeLevel.nxtAtom (locAll locs) X.fs X.nx a = true) :=
  atomRow_rec (fun v ↦ by rw [locAll_cell, vcell, vcOk_sound hv]) h h0

end

end LeanVM.Guest.BytecodeLevel.CompletenessCerts

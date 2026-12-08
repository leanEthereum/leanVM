/-
  LeanVM.Guest.Emit.AtomFacts

  What an atom's instructions give when the run passes them: the atom's relation on the words
  of its values' cells, whatever builds the code.
-/

module

public import LeanVM.Guest.CheckSound
public import LeanVM.Guest.Local.Step
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two

/-!
# An atom's instructions

The soundness of an emitter, generic over how it lays code out. A value `v` of a core function
sits in frame cell `cell v`, and its word is the frame's (`valOf`, `Check.wd`). `kn o = some s`
names a cell the frame is known to hold, `s` (`Local.CellIs`): its zero and one cells, a frame
address, a power of `g`.

**Lowerings** (`Lowers cell kn a is`): the instruction lists an atom `a` may be emitted as, every
shape the window checks accept (`Check.atomOk`): a constant's
`SET` of its limbs, a sum's `XOR` of the three cells in any order, a product's `MUL` in either
order, a copy or an equality as one cell, a `MUL` by the one cell or an `XOR` into the zero cell
(`Same`), a load or a touch's `DEREF`, `!=`'s `MUL` and `SET` of `1`, the range check's
`DEREF`, `MUL`, `DEREF`, `assert_in_k`'s `JUMP` on the zero cell, `KECCAK` on its values' cells,
a frame address's `MUL` of a frame address cell by a power of `g` (or its `SET` first), and a
hint's none.

**What it gives.** `Lowers.holds`: each instruction holding (`Local.InsHolds`, what the run
passing it establishes of the final memory) and the known cells holding, the atom holds under
`valOf L fp cell`. Each instruction's own effect is a lemma (`wd_xor`, `wd_mul`, `wd_set`,
`load_deref`, `inK_jump`, `keccak_cells`). `Lowers.run`: a run at the lowering's first offset
passes every instruction (the `JUMP` on a zero cell falls through) and reaches the offset after
it, the atom holding; `LowersL.run`, the same for a block of atoms, and `holdsList_atoms` reads
the block's statements' relation off its atoms'.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local

@[expose] public section

/-! ## The valuation of the cells -/

/-- The valuation of a frame whose value `v` sits in cell `cell v`: the word there. -/
noncomputable def valOf {κ : ℕ} (L : MemoryImage κ) (fp : K) (cell : Core.V → ℕ) : Core.Val :=
  fun v ↦ wd L fp (cell v)

/-! ## One instruction's effect on the words of its cells -/

section Effects

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc : ℕ}

theorem wd_xor {a b c : ℕ} (h : Guest.Holds L pc fp (.xor a b c)) : wd L fp c = wd L fp a + wd L fp b := by
  obtain ⟨vA, vB, hA, hB, hC⟩ := h
  rw [wd_of hA, wd_of hB, wd_of hC]

theorem wd_mul {a b c : ℕ} (h : Guest.Holds L pc fp (.mul a b c)) : wd L fp c = wd L fp a * wd L fp b := by
  obtain ⟨vA, vB, hA, hB, hC⟩ := h
  rw [wd_of hA, wd_of hB, wd_of hC]

theorem wd_set {o k0 k1 : ℕ} (h : Guest.Holds L pc fp (.set o k0 k1)) :
    wd L fp o = OffsetInstruction.immediateWord k0 k1 :=
  wd_of h

/-- A `SET` of a word's limbs. -/
theorem wd_set_limbs {o : ℕ} {x : E} (h : Guest.Holds L pc fp (.set o (limbNat x 0) (limbNat x 1))) :
    wd L fp o = x := by
  rw [wd_set h, ← eq_imm_of_limbs rfl rfl]

theorem imm_one : OffsetInstruction.immediateWord 1 0 = (1 : E) := (imm_of_ofBits rfl).trans ofK_one

theorem load_deref {p off d : ℕ} (h : Guest.Holds L pc fp (.deref p off d .cell)) :
    Core.LoadHolds L.read (wd L fp p) off (wd L fp d) := by
  obtain ⟨vp, v3, hp, hpK, h3, hs⟩ := h
  rw [wd_of hp, wd_of h3]
  exact ⟨hpK, hs⟩

theorem inK_jump {oc od of : ℕ} (h : (Exec.Atom.jump oc od of).Holds L fp) :
    IsInK (wd L fp oc) ∧ IsInK (wd L fp od) ∧ IsInK (wd L fp of) := by
  obtain ⟨c, d, f, hc, hd, hf, hcK, hdK, hfK⟩ := h
  rw [wd_of hc, wd_of hd, wd_of hf]
  exact ⟨hcK, hdK, hfK⟩

/-- A `KECCAK`'s relation on the words of the cells it reads and writes. -/
theorem keccak_cells {m0 m1 m2 m3 tail b8 cap out : ℕ} {mode : KeccakMode}
    (h : Guest.Holds L pc fp (.keccak m0 m1 m2 m3 tail b8 cap out mode)) :
    KeccakCellsRelation (Core.cells13 ((keccakIns m0 m1 m2 m3 tail b8 cap).map (wd L fp)))
      (Core.cells13 ((keccakOuts out mode.cellCount).map (wd L fp))) mode := by
  obtain ⟨input, output, hin, hout, hk⟩ := h
  have ei : Core.cells13 ((keccakIns m0 m1 m2 m3 tail b8 cap).map (wd L fp)) = input := by
    funext c
    rw [Core.cells13, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [keccakIns]), Option.map_some, Option.getD_some,
      List.getElem_eq_getD 0, keccakIns_getD _ _ _ _ _ _ _ c.isLt]
    exact wd_of (hin c)
  have eo : ∀ c : Fin 13, c.val < mode.cellCount →
      Core.cells13 ((keccakOuts out mode.cellCount).map (wd L fp)) c = output c := by
    intro c hc
    rw [Core.cells13, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [keccakOuts]; exact hc), Option.map_some, Option.getD_some,
      List.getElem_eq_getD 0, keccakOuts_getD _ _ hc]
    exact wd_of (hout c hc)
  rw [ei]
  exact fun c hc ↦ (eo c hc).trans (hk c hc)

/-- A known cell's word. -/
theorem wd_cellIs {o : ℕ} {s : Sym} (h : CellIs L fp o s) : wd L fp o = s.val fp := wd_of h

theorem wd_one {o : ℕ} (h : CellIs L fp o (.gp 0)) : wd L fp o = 1 := by
  rw [wd_cellIs h, Sym.val, gpow_zero', ofK_one]

theorem wd_zero {o : ℕ} (h : CellIs L fp o .zero) : wd L fp o = 0 := wd_cellIs h

end Effects

/-! ## Lowerings -/

/-- **Two cells hold one word by instructions `is`**: one cell, a `MUL` of one by the one cell
(`g^0`) into the other, or an `XOR` of the two into the zero cell. -/
inductive Same (kn : ℕ → Option Sym) : ℕ → ℕ → List OffsetInstruction → Prop
  | refl (a : ℕ) : Same kn a a []
  | mulOne {a b : ℕ} (x y z : ℕ) (hy : kn y = some (.gp 0)) (h : (x = a ∧ z = b) ∨ (x = b ∧ z = a)) :
      Same kn a b [.mul x y z]
  | oneMul {a b : ℕ} (x y z : ℕ) (hy : kn y = some (.gp 0)) (h : (x = a ∧ z = b) ∨ (x = b ∧ z = a)) :
      Same kn a b [.mul y x z]
  | xorZero {a b : ℕ} (x y z : ℕ) (hz : kn z = some .zero) (h : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
      Same kn a b [.xor x y z]

/-- **The instructions an atom may be emitted as**, on its values' cells `cell`, the known cells
`kn`. -/
inductive Lowers (cell : Core.V → ℕ) (kn : ℕ → Option Sym) : Core.Atom → List OffsetInstruction → Prop
  | const (d : Core.V) (c : E) : Lowers cell kn (.const d c) [.set (cell d) (limbNat c 0) (limbNat c 1)]
  | add (d a b : Core.V) (x y z : ℕ) (h : perm3 x y z (cell a) (cell b) (cell d) = true) :
      Lowers cell kn (.add d a b) [.xor x y z]
  | mul (d a b : Core.V) (x y : ℕ) (h : (x = cell a ∧ y = cell b) ∨ (x = cell b ∧ y = cell a)) :
      Lowers cell kn (.mul d a b) [.mul x y (cell d)]
  | copy (d s : Core.V) {is : List OffsetInstruction} (h : Same kn (cell d) (cell s) is) :
      Lowers cell kn (.copy d s) is
  | load (d p : Core.V) (off : ℕ) : Lowers cell kn (.load d p off) [.deref (cell p) off (cell d) .cell]
  | assertEq (a b : Core.V) {is : List OffsetInstruction} (h : Same kn (cell a) (cell b) is) :
      Lowers cell kn (.assertEq a b) is
  | assertNe (x i p : Core.V) (u v : ℕ) (h : (u = cell x ∧ v = cell i) ∨ (u = cell i ∧ v = cell x)) :
      Lowers cell kn (.assertNe x i p) [.mul u v (cell p), .set (cell p) 1 0]
  | assertNeSet (x i p : Core.V) (u v : ℕ) (h : (u = cell x ∧ v = cell i) ∨ (u = cell i ∧ v = cell x)) :
      Lowers cell kn (.assertNe x i p) [.set (cell p) 1 0, .mul u v (cell p)]
  | rangeCheck (x y t1 t2 k : Core.V) (u v : ℕ)
      (h : (u = cell x ∧ v = cell y) ∨ (u = cell y ∧ v = cell x)) :
      Lowers cell kn (.rangeCheck x y t1 t2 k)
        [.deref (cell x) 0 (cell t1) .cell, .mul u v (cell k), .deref (cell y) 0 (cell t2) .cell]
  | assertInK (a b : Core.V) (oc : ℕ) (hz : kn oc = some .zero) :
      Lowers cell kn (.assertInK a b) [.jump oc (cell a) (cell b)]
  | keccak (ins outs : List Core.V) (inOdd outOdd : Bool) (m0 m1 m2 m3 tail b8 cap out : ℕ)
      (oC : KeccakOutputCells) (hi : ins.map cell = keccakIns m0 m1 m2 m3 tail b8 cap)
      (ho : outs.map cell = keccakOuts out oC.cellCount) :
      Lowers cell kn (.keccak ins outs inOdd outOdd)
        [.keccak m0 m1 m2 m3 tail b8 cap out (.cells inOdd outOdd oC)]
  | keccakMode (ins outs : List Core.V) (mode : KeccakMode) (m0 m1 m2 m3 tail b8 cap out : ℕ)
      (hi : ins.map cell = keccakIns m0 m1 m2 m3 tail b8 cap)
      (ho : outs.map cell = keccakOuts out mode.cellCount) :
      Lowers cell kn (.keccakMode ins outs mode) [.keccak m0 m1 m2 m3 tail b8 cap out mode]
  | frameAddr (p : Core.V) (run : List Core.V) (x y e1 e2 : ℕ) (hx : kn x = some (.fpg e1))
      (hy : kn y = some (.gp e2)) (hr : ∀ k (hk : k < run.length), cell run[k] = e1 + e2 + k) :
      Lowers cell kn (.frameAddr p run) [.mul x y (cell p)]
  | frameAddrSet (p : Core.V) (run : List Core.V) (x y e1 e2 k0 : ℕ) (hx : kn x = some (.fpg e1))
      (hk : K.ofBits k0 = addressOfIndex e2) (hr : ∀ k (hk : k < run.length), cell run[k] = e1 + e2 + k) :
      Lowers cell kn (.frameAddr p run) [.set y k0 0, .mul x y (cell p)]
  | touch (t p : Core.V) : Lowers cell kn (.touch t p) [.deref (cell p) 0 (cell t) .cell]
  | hint (h : Core.Hint) : Lowers cell kn (.hint h) []

/-- A block of atoms emitted one after the other. -/
inductive LowersL (cell : Core.V → ℕ) (kn : ℕ → Option Sym) : List Core.Atom → List OffsetInstruction → Prop
  | nil : LowersL cell kn [] []
  | cons {a : Core.Atom} {as : List Core.Atom} {is is' : List OffsetInstruction} (h : Lowers cell kn a is)
      (t : LowersL cell kn as is') : LowersL cell kn (a :: as) (is ++ is')

/-! ## What a lowering gives -/

section Holds

variable {κ : ℕ} {L : MemoryImage κ} {fp : K} {cell : Core.V → ℕ} {kn : ℕ → Option Sym}

/-- The known cells hold. -/
def KnHolds (L : MemoryImage κ) (fp : K) (kn : ℕ → Option Sym) : Prop :=
  ∀ o s, kn o = some s → CellIs L fp o s

/-- Every instruction of `is` held where the run passed it. -/
def InsAll (L : MemoryImage κ) (fp : K) (is : List OffsetInstruction) : Prop :=
  ∀ ins ∈ is, ∃ pc, InsHolds L fp pc ins

theorem InsAll.head {ins : OffsetInstruction} {is : List OffsetInstruction} (h : InsAll L fp (ins :: is)) :
    ∃ pc, InsHolds L fp pc ins :=
  h ins List.mem_cons_self

theorem InsAll.tail {ins : OffsetInstruction} {is : List OffsetInstruction} (h : InsAll L fp (ins :: is)) :
    InsAll L fp is :=
  fun i hi ↦ h i (List.mem_cons_of_mem _ hi)

theorem InsAll.left {is is' : List OffsetInstruction} (h : InsAll L fp (is ++ is')) : InsAll L fp is :=
  fun i hi ↦ h i (List.mem_append_left _ hi)

theorem InsAll.right {is is' : List OffsetInstruction} (h : InsAll L fp (is ++ is')) : InsAll L fp is' :=
  fun i hi ↦ h i (List.mem_append_right _ hi)

/-- **Two cells by `Same`** hold one word. -/
theorem Same.wd {a b : ℕ} {is : List OffsetInstruction} (h : Same kn a b is) (hkn : KnHolds L fp kn)
    (hi : InsAll L fp is) : wd L fp a = wd L fp b := by
  cases h with
  | refl => rfl
  | mulOne x y z hy h =>
    obtain ⟨pc, hh⟩ := hi.head
    have e := wd_mul (pc := pc) hh
    rw [wd_one (hkn _ _ hy), mul_one] at e
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.symm
    · exact e
  | oneMul x y z hy h =>
    obtain ⟨pc, hh⟩ := hi.head
    have e := wd_mul (pc := pc) hh
    rw [wd_one (hkn _ _ hy), one_mul] at e
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.symm
    · exact e
  | xorZero x y z hz h =>
    obtain ⟨pc, hh⟩ := hi.head
    have e := wd_xor (pc := pc) hh
    rw [wd_zero (hkn _ _ hz)] at e
    have e' := eq_of_add_eq_zero e.symm
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e'
    · exact e'.symm

/-- **An atom holds by its lowering**: its instructions holding where the run passed them and
the known cells holding, the atom's relation holds on the words of its values' cells. -/
theorem Lowers.holds {a : Core.Atom} {is : List OffsetInstruction} (hl : Lowers cell kn a is)
    (hkn : KnHolds L fp kn) (hi : InsAll L fp is) : a.Holds L.read (valOf L fp cell) := by
  cases hl with
  | const d c =>
    obtain ⟨pc, hh⟩ := hi.head
    exact wd_set_limbs (pc := pc) hh
  | add d a b x y z h =>
    obtain ⟨pc, vX, vY, hX, hY, hZ⟩ := hi.head
    exact perm3_sound h hX hY hZ
  | mul d a b x y h =>
    obtain ⟨pc, hh⟩ := hi.head
    show wd L fp _ = wd L fp _ * wd L fp _
    rw [wd_mul (pc := pc) hh]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  | copy d s h => exact h.wd hkn hi
  | load d p off =>
    obtain ⟨pc, hh⟩ := hi.head
    exact load_deref (pc := pc) hh
  | assertEq a b h =>
    show wd L fp _ + wd L fp _ = 0
    rw [h.wd hkn hi, CharTwo.add_self_eq_zero]
  | assertNe x i p u v h =>
    obtain ⟨pc, hm⟩ := hi.head
    obtain ⟨pc', hs⟩ := hi.tail.head
    have e1 := wd_mul (pc := pc) hm
    have e2 := wd_set (pc := pc') hs
    rw [imm_one] at e2
    refine ⟨?_, e2⟩
    show wd L fp _ = wd L fp _ * wd L fp _
    rw [e1]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  | assertNeSet x i p u v h =>
    obtain ⟨pc', hs⟩ := hi.head
    obtain ⟨pc, hm⟩ := hi.tail.head
    have e1 := wd_mul (pc := pc) hm
    have e2 := wd_set (pc := pc') hs
    rw [imm_one] at e2
    refine ⟨?_, e2⟩
    show wd L fp _ = wd L fp _ * wd L fp _
    rw [e1]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  | rangeCheck x y t1 t2 k u v h =>
    obtain ⟨pc1, h1⟩ := hi.head
    obtain ⟨pc2, h2⟩ := hi.tail.head
    obtain ⟨pc3, h3⟩ := hi.tail.tail.head
    refine ⟨load_deref (pc := pc1) h1, ?_, load_deref (pc := pc3) h3⟩
    show wd L fp _ = wd L fp _ * wd L fp _
    rw [wd_mul (pc := pc2) h2]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _
  | assertInK a b oc hz =>
    obtain ⟨pc, hh⟩ := hi.head
    exact (inK_jump (L := L) hh).2
  | keccak ins outs inOdd outOdd m0 m1 m2 m3 tail b8 cap out oC hI hO =>
    obtain ⟨pc, hh⟩ := hi.head
    have hk := keccak_cells (pc := pc) hh
    have eI : ins.map (valOf L fp cell) = (keccakIns m0 m1 m2 m3 tail b8 cap).map (wd L fp) := by
      rw [← hI, List.map_map]; rfl
    have eO : outs.map (valOf L fp cell) = (keccakOuts out oC.cellCount).map (wd L fp) := by
      rw [← hO, List.map_map]; rfl
    refine ⟨?_, oC, ?_, ?_⟩
    · have := congrArg List.length hI
      rwa [List.length_map, keccakIns_eq] at this
    · have := congrArg List.length hO
      rwa [List.length_map, keccakOuts_length] at this
    · rw [eI, eO]
      exact hk
  | keccakMode ins outs mode m0 m1 m2 m3 tail b8 cap out hI hO =>
    obtain ⟨pc, hh⟩ := hi.head
    have hk := keccak_cells (pc := pc) hh
    have eI : ins.map (valOf L fp cell) = (keccakIns m0 m1 m2 m3 tail b8 cap).map (wd L fp) := by
      rw [← hI, List.map_map]; rfl
    have eO : outs.map (valOf L fp cell) = (keccakOuts out mode.cellCount).map (wd L fp) := by
      rw [← hO, List.map_map]; rfl
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg List.length hI
      rwa [List.length_map, keccakIns_eq] at this
    · have := congrArg List.length hO
      rwa [List.length_map, keccakOuts_length] at this
    · rw [eI, eO]
      exact hk
  | frameAddr p run x y e1 e2 hx hy hr =>
    obtain ⟨pc, hh⟩ := hi.head
    exact addr_of (pc := pc) (hkn _ _ hx) (hkn _ _ hy) hh hr
  | frameAddrSet p run x y e1 e2 k0 hx hk hr =>
    obtain ⟨pc, hs⟩ := hi.head
    obtain ⟨pc', hh⟩ := hi.tail.head
    have hy : CellIs L fp y (.gp e2) := by
      show L.read _ = _
      rw [Sym.val, ← imm_of_ofBits hk]
      exact hs
    exact addr_of (pc := pc') (hkn _ _ hx) hy hh hr
  | touch t p =>
    obtain ⟨pc, hh⟩ := hi.head
    exact load_deref (pc := pc) hh
  | hint h => trivial
where
  /-- A frame address: `fp[z] = fp[x]·fp[y]` with `fp[x] = fp·g^e1`, `fp[y] = g^e2`, the run at
  `fp·g^(e1+e2)`. -/
  addr_of {x y e1 e2 pc : ℕ} {p : Core.V} {run : List Core.V} (hx : CellIs L fp x (.fpg e1))
      (hy : CellIs L fp y (.gp e2)) (hh : Guest.Holds L pc fp (.mul x y (cell p)))
      (hr : ∀ k (hk : k < run.length), cell run[k] = e1 + e2 + k) :
      (Core.Atom.frameAddr p run).Holds L.read (valOf L fp cell) := by
    have hp : wd L fp (cell p) = ofK (fp * addressOfIndex (e1 + e2)) := by
      rw [wd_mul (pc := pc) hh, wd_cellIs hx, wd_cellIs hy, Sym.val, Sym.val, ← ofK_mul, mul_assoc,
        addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
    show IsInK (wd L fp (cell p)) ∧ _
    rw [hp]
    refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, fun k hk w hw ↦ ?_⟩
    have hl : (ofK (fp * addressOfIndex (e1 + e2))).limb 0 = fp * addressOfIndex (e1 + e2) := by simp
    have ha : fp * addressOfIndex (e1 + e2) * addressOfIndex k = fp * addressOfIndex (e1 + e2 + k) := by
      rw [mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
    change L.read ((wd L fp (cell p)).limb 0 * addressOfIndex k) = some w at hw
    rw [hp, hl, ha] at hw
    show w = wd L fp (cell run[k])
    rw [hr k hk]
    exact (wd_of hw).symm

/-- **A block's atoms hold by its lowering.** -/
theorem LowersL.holds {as : List Core.Atom} {is : List OffsetInstruction} (hl : LowersL cell kn as is)
    (hkn : KnHolds L fp kn) (hi : InsAll L fp is) : ∀ a ∈ as, a.Holds L.read (valOf L fp cell) := by
  induction hl with
  | nil => intro a ha; simp at ha
  | cons h t ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.holds hkn hi.left
    · exact ih hi.right a ha

end Holds

/-! ## The run through a lowering -/

section Run

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {fp : K} {entry : ℕ}
  {code : List OffsetInstruction} {cell : Core.V → ℕ} {kn : ℕ → Option Sym}

/-- **An instruction the run falls through**: not a `JUMP`, or a `JUMP` on a zero cell. -/
def FallsThrough (L : MemoryImage κ) (fp : K) : OffsetInstruction → Prop
  | .jump oc _ _ => L.read (fp * addressOfIndex oc) = some 0
  | _ => True

/-- `is` is the code from offset `w`. -/
def CodeAt (code : List OffsetInstruction) (w : ℕ) (is : List OffsetInstruction) : Prop :=
  ∀ j, j < is.length → code[w + j]? = is[j]?

theorem CodeAt.head {w : ℕ} {ins : OffsetInstruction} {is : List OffsetInstruction}
    (h : CodeAt code w (ins :: is)) : code[w]? = some ins := by
  simpa using h 0 (by simp)

theorem CodeAt.tail {w : ℕ} {ins : OffsetInstruction} {is : List OffsetInstruction}
    (h : CodeAt code w (ins :: is)) : CodeAt code (w + 1) is := fun j hj ↦ by
  have := h (j + 1) (by simpa using hj)
  rwa [show w + (j + 1) = w + 1 + j by omega, List.getElem?_cons_succ] at this

theorem CodeAt.left {w : ℕ} {is is' : List OffsetInstruction} (h : CodeAt code w (is ++ is')) :
    CodeAt code w is := fun j hj ↦ by
  have := h j (by simp; omega)
  rwa [List.getElem?_append_left hj] at this

theorem CodeAt.right {w : ℕ} {is is' : List OffsetInstruction} (h : CodeAt code w (is ++ is')) :
    CodeAt code (w + is.length) is' := fun j hj ↦ by
  have := h (is.length + j) (by simp; omega)
  rwa [show w + (is.length + j) = w + is.length + j by omega,
    List.getElem?_append_right (by omega), show is.length + j - is.length = j by omega] at this

theorem CodeAt.append {w : ℕ} {is is' : List OffsetInstruction} (h : CodeAt code w is)
    (h' : CodeAt code (w + is.length) is') : CodeAt code w (is ++ is') := fun j hj ↦ by
  by_cases hl : j < is.length
  · rw [List.getElem?_append_left hl]
    exact h j hl
  · rw [List.getElem?_append_right (by omega)]
    have := h' (j - is.length) (by simp at hj; omega)
    rwa [show w + is.length + (j - is.length) = w + j by omega] at this

/-- **A straight run**: from offset `w`, with `k` steps left, the run passes every instruction of
`is` (each falling through), each holding, and reaches offset `w + is.length` with
`k - is.length` steps left. -/
theorem run_straight (hf : Fetches prog entry code) :
    ∀ (is : List OffsetInstruction) {w k : ℕ}, CodeAt code w is → (∀ ins ∈ is, FallsThrough L fp ins) →
      SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩ →
      ∃ k', k = k' + is.length ∧ (∀ j ins, is[j]? = some ins → InsHolds L fp (entry + w + j) ins) ∧
        SafeReached prog L k' ⟨addressOfIndex (entry + w + is.length), fp⟩
  | [], w, k, _, _, hs => ⟨k, rfl, fun j ins h ↦ by simp at h, hs⟩
  | ins :: is, w, k, hc, hft, hs => by
    have hw := hc.head
    have hstep : ∃ k₁, k = k₁ + 1 ∧ OffHolds L fp entry code w ∧
        SafeReached prog L k₁ ⟨addressOfIndex (entry + w + 1), fp⟩ := by
      cases ins with
      | jump oc od of => exact step_zero hf hw (hft _ List.mem_cons_self) hs
      | xor => exact step_plain hf hw rfl hs
      | mul => exact step_plain hf hw rfl hs
      | set => exact step_plain hf hw rfl hs
      | deref => exact step_plain hf hw rfl hs
      | keccak => exact step_plain hf hw rfl hs
    obtain ⟨k₁, rfl, hoff, hs₁⟩ := hstep
    rw [show entry + w + 1 = entry + (w + 1) by omega] at hs₁
    obtain ⟨k', rfl, hall, hs'⟩ :=
      run_straight hf is hc.tail (fun i hi ↦ hft i (List.mem_cons_of_mem _ hi)) hs₁
    refine ⟨k', by simp; omega, fun j ins' hj ↦ ?_, by
      rw [show entry + w + (ins :: is).length = entry + (w + 1) + is.length by simp; omega]; exact hs'⟩
    cases j with
    | zero =>
      obtain rfl : ins = ins' := by simpa using hj
      simpa using hoff _ hw
    | succ j =>
      have := hall j ins' (by simpa using hj)
      rwa [show entry + (w + 1) + j = entry + w + (j + 1) by omega] at this

theorem insAll_of_run {is : List OffsetInstruction} {w : ℕ}
    (h : ∀ j ins, is[j]? = some ins → InsHolds L fp (entry + w + j) ins) : InsAll L fp is := by
  intro ins hi
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
  exact ⟨_, h j _ (List.getElem?_eq_getElem hj)⟩

theorem Same.falls {a b : ℕ} {is : List OffsetInstruction} (h : Same kn a b is) :
    ∀ ins ∈ is, FallsThrough L fp ins := by
  cases h <;> simp [FallsThrough]

theorem Lowers.falls {a : Core.Atom} {is : List OffsetInstruction} (hl : Lowers cell kn a is)
    (hkn : KnHolds L fp kn) : ∀ ins ∈ is, FallsThrough L fp ins := by
  cases hl with
  | copy d s h => exact h.falls
  | assertEq a b h => exact h.falls
  | assertInK a b oc hz =>
    intro ins hi
    rw [List.mem_singleton] at hi
    subst hi
    exact hkn _ _ hz
  | _ => simp [FallsThrough]

theorem LowersL.falls {as : List Core.Atom} {is : List OffsetInstruction} (hl : LowersL cell kn as is)
    (hkn : KnHolds L fp kn) : ∀ ins ∈ is, FallsThrough L fp ins := by
  induction hl with
  | nil => intro ins hi; simp at hi
  | cons h t ih =>
    intro ins hi
    rcases List.mem_append.mp hi with hi | hi
    · exact h.falls hkn ins hi
    · exact ih ins hi

/-- **The run through an atom's lowering**: from its first offset, the run reaches the offset
after it, the atom holding on the words of its values' cells. -/
theorem Lowers.run (hf : Fetches prog entry code) {a : Core.Atom} {is : List OffsetInstruction}
    (hl : Lowers cell kn a is) (hkn : KnHolds L fp kn) {w k : ℕ} (hc : CodeAt code w is)
    (hs : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + is.length ∧ a.Holds L.read (valOf L fp cell) ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + is.length), fp⟩ := by
  obtain ⟨k', rfl, hall, hs'⟩ := run_straight hf is hc (hl.falls hkn) hs
  exact ⟨k', rfl, hl.holds hkn (insAll_of_run hall), hs'⟩

/-- **The run through a block's lowering**: from its first offset, the run reaches the offset
after it, every atom holding. -/
theorem LowersL.run (hf : Fetches prog entry code) {as : List Core.Atom} {is : List OffsetInstruction}
    (hl : LowersL cell kn as is) (hkn : KnHolds L fp kn) {w k : ℕ} (hc : CodeAt code w is)
    (hs : SafeReached prog L k ⟨addressOfIndex (entry + w), fp⟩) :
    ∃ k', k = k' + is.length ∧ (∀ a ∈ as, a.Holds L.read (valOf L fp cell)) ∧
      SafeReached prog L k' ⟨addressOfIndex (entry + w + is.length), fp⟩ := by
  obtain ⟨k', rfl, hall, hs'⟩ := run_straight hf is hc (hl.falls hkn) hs
  exact ⟨k', rfl, hl.holds hkn (insAll_of_run hall), hs'⟩

end Run

/-! ## A block of atoms as statements -/

section Stmts

variable {C : Core.CallRel} {rd : Core.Reader} {σ : Core.Val}

/-- **A block of atoms, then `ss`**, holds when its atoms and then `ss` do. -/
theorem holdsList_atoms (as : List Core.Atom) (ss : List Core.Stmt) (next : Prop) (kret : List E → Prop) :
    Core.Stmt.HoldsList C rd σ (as.map .atom ++ ss) next kret ↔
      (∀ a ∈ as, a.Holds rd σ) ∧ Core.Stmt.HoldsList C rd σ ss next kret := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.cons_append, Core.Stmt.HoldsList, Core.Stmt.Holds, ih,
      List.mem_cons, forall_eq_or_imp, and_assoc]

end Stmts

end

end LeanVM.Guest.EmitFacts

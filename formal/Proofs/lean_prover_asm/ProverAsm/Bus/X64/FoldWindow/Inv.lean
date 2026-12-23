module

public import ProverAsm.Bus.X64.FoldWindow.Row
public import ProverAsm.Bus.X64.FoldWindow.Iter
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.LayoutTables.Heap
public import ProverAsm.Commit.X64.Merkle.Eval

/-!
# `fold_scalar`'s window: the loops' invariants

From `h7` on every cut knows the runs' buffer and count (`SrchB`), the rows' `Vec` and the challenge at
ghosts 25 and 26 (`B1`), the rows done at the output (`Done`: the first `k` rows from the base), and
the rows' iterator at the next row (`It`, over `Iter.ItOk` and the peek's registers `PeekOk`). In a
slot (`Sl`: its address at ghost 43, its scalars at 44, those left after it at 33) the cuts of a
row's half (`QH`) know the rows staged at the frame's 96 (`Staged`) and the slot's scalars left (45);
the slot's copy (`QC`) the slot's rows staged whole.
-/

namespace ProverAsm.Bus.X64.FoldWindow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr

@[expose] public section

/-- A flag: a register's low byte. -/
def flag (x : BitVec 64) : Nat := x.toNat % 256

/-- The peek's registers: R15 its state (`0` none, `1` peeked into R9, `2` the rows done), R11 the
next run's address; run `ν` the next one. -/
def PeekOk (id : List (Nat × Nat)) (m0 : MachineData) (ν pk : Nat) (r9 r11 : BitVec 64) : Prop :=
  pk ≤ 2 ∧ ν ≤ id.length ∧ (pk = 0 → r11 = pA m0 + BitVec.ofNat 64 (16 * ν)) ∧
    (pk = 1 → (ν < id.length ∧ r9 = pA m0 + BitVec.ofNat 64 (16 * ν) ∧
        r11 = pA m0 + BitVec.ofNat 64 (16 * (ν + 1))) ∨
      (ν = id.length ∧ r9 = 0#64 ∧ r11 = pA m0 + BitVec.ofNat 64 (16 * ν)))

/-- **The rows' iterator at the next row `p`** of the rows `.. E`, its front's flag `fl`: the
front's rows (R13, R14), the position (RBP), the peek (R15, R9, R11), and once a run is out the
rows' `Vec` and the challenge in R12 and R8 (ghosts 41, 42). -/
def It (id : List (Nat × Nat)) (m0 : MachineData) (E p fl : Nat) (g : Nat → BitVec 64) : Prop :=
  ∃ ν, ItOk id E p fl (g 35).toNat (g 36).toNat (g 37).toNat (g 38).toNat ν ∧
    PeekOk id m0 ν (g 38).toNat (g 39) (g 40) ∧ (fl ≠ 2 → g 41 = vA m0 ∧ g 42 = xA m0)

/-- From `h7` on: the runs' buffer and count, the rows' `Vec` and the challenge (ghosts 25, 26). -/
def B1 (id : List (Nat × Nat)) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  SrchB id m0 g ∧ g 25 = vA m0 ∧ g 26 = xA m0

/-- **The rows done**: the first `k` rows from the base at the output. -/
def Done (values : Array E) (r : E) (id : List (Nat × Nat)) (base : Nat) (m0 : MachineData) (k : Nat)
    (d : MachineData) : Prop :=
  EsAt d.dmem (reg m0 .rdx) (rowsL values r id base k)

/-- **The slot** of the rows `k0 ..`: its address (ghost 43), its scalars (44), the scalars left after
it (33), the next slot's address (32). -/
structure Sl (n : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (k0 : Nat) : Prop where
  lt : k0 < n
  a : g 43 = reg m0 .rdx + BitVec.ofNat 64 (96 * k0)
  sz : (g 44).toNat = min 8 (4 * (n - k0))
  left : (g 33).toNat = 4 * (n - k0) - (g 44).toNat
  next : g 32 = g 43 + BitVec.ofNat 64 (24 * (g 44).toNat)

/-- **The rows staged**: `j` rows from `b` at the frame's 96. -/
def Staged (values : Array E) (r : E) (id : List (Nat × Nat)) (g : Nat → BitVec 64) (b j : Nat)
    (d : MachineData) : Prop :=
  EsAt d.dmem (g 17 + BitVec.ofNat 64 96) (rowsL values r id b j)

/-- **A slot's half**: `j` of the slot's rows from `k0` staged, the slot's scalars left (ghost 45),
the stage's next half (46), the iterator at the next row. -/
structure QH (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (k0 j fl : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  b1 : B1 id m0 g
  sl : Sl n m0 g k0
  left : (g 45).toNat + 4 * j = (g 44).toNat
  more : 0 < (g 45).toNat
  stg : g 46 = g 17 + BitVec.ofNat 64 (96 + 96 * j)
  done : Done values r id base m0 k0 d
  staged : Staged values r id g (base + k0) j d
  it : It id m0 (base + n) (base + k0 + j) fl g

/-- **A slot's head**: `k` rows done, the scalars left at ghost 33, the next slot's address at 32. -/
def Q7 (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  B1 id m0 g ∧ ∃ k, k < n ∧ (g 33).toNat = 4 * (n - k) ∧ g 32 = reg m0 .rdx + BitVec.ofNat 64 (96 * k) ∧
    Done values r id base m0 k d ∧ It id m0 (base + n) (base + k) (flag (g 34)) g

/-- The kinds of the regions `rs1`: `rs0`'s, the rows' `Vec` and the challenge. -/
def ks1 : List Kd := ks0 ++ [.obj, .obj]

/-- **A slot's copy**: its rows staged whole. -/
structure QC (n : Nat) (id : List (Nat × Nat)) (values : Array E) (r : E) (base : Nat) (m0 : MachineData)
    (k0 fl : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  b1 : B1 id m0 g
  sl : Sl n m0 g k0
  done : Done values r id base m0 k0 d
  staged : Staged values r id g (base + k0) ((g 44).toNat / 4) d
  it : It id m0 (base + n) (base + k0 + (g 44).toNat / 4) fl g

end

/-! ## Ghosts an edge keeps -/

public section

theorem gOf_keepAll [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g)
    {l : List Nat} (h : l.all (fun j => σ.lookup j == none) = true) : ∀ j ∈ l, gOf σ env j = g j := fun j hj => by
  rw [gOf_keep (by simpa using List.all_eq_true.mp h j hj), hv]

/-- **The slot's scalars left kept** (ghosts 33 and 45): what the measure of the loops reads. -/
@[expose] def K3 (g g' : Nat → BitVec 64) : Prop := g' 33 = g 33 ∧ g' 45 = g 45

theorem k3_keep [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env}
    (h : [33, 45].all (fun j => σ.lookup j == none) = true) : K3 env.vars (gOf σ env) :=
  ⟨gOf_keepAll rfl h 33 (by simp), gOf_keepAll rfl h 45 (by simp)⟩

theorem k3_sub {l : List Nat} {σ : List (Nat × Sym)} (h : l.all (fun j => σ.lookup j == none) = true)
    (h33 : 33 ∈ l) (h45 : 45 ∈ l) : [33, 45].all (fun j => σ.lookup j == none) = true := by
  simp only [List.all_eq_true] at h ⊢
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact h _ h33
  · exact h _ h45

/-- The iterator's ghosts. -/
@[expose] def itG : List Nat := [35, 36, 37, 38, 39, 40, 41, 42]

theorem It.congr {id : List (Nat × Nat)} {m0 : MachineData} {E p fl : Nat} {g g' : Nat → BitVec 64}
    (h : It id m0 E p fl g) (he : ∀ j ∈ itG, g' j = g j) : It id m0 E p fl g' := by
  obtain ⟨ν, h1, h2, h3⟩ := h
  have e : ∀ j ∈ itG, g' j = g j := he
  simp only [itG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e35, e36, e37, e38, e39, e40, e41, e42⟩ := e
  exact ⟨ν, by rwa [e35, e36, e37, e38], by rwa [e38, e39, e40], fun hf => by rw [e41, e42]; exact h3 hf⟩

/-- `B1`'s ghosts. -/
@[expose] def b1G : List Nat := [25, 26, 112, 113]

theorem B1.congr {id : List (Nat × Nat)} {m0 : MachineData} {g g' : Nat → BitVec 64} (h : B1 id m0 g)
    (he : ∀ j ∈ b1G, g' j = g j) : B1 id m0 g' := by
  have e : ∀ j ∈ b1G, g' j = g j := he
  simp only [b1G, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e25, e26, e112, e113⟩ := e
  obtain ⟨⟨h112, h113⟩, h25, h26⟩ := h
  exact ⟨⟨by rw [e112]; exact h112, by rw [e113]; exact h113⟩, by rw [e25]; exact h25, by rw [e26]; exact h26⟩

end

/-! ## The iterator -/

public section

variable {id : List (Nat × Nat)} {m0 : MachineData} {En p fl : Nat} {g g' : Nat → BitVec 64}

/-- With no front, or a front used up, the position is the next row. -/
theorem It.pos (h : It id m0 En p fl g) (hp : fl = 2 ∨ (g 36).toNat ≤ (g 35).toNat) : (g 37).toNat = p := by
  obtain ⟨ν, ok, -, -⟩ := h
  rcases hp with hp | hp
  · exact ok.none hp
  · by_cases hf : fl = 2
    · exact ok.none hf
    · obtain ⟨-, h1, h2, h3, -⟩ := ok.front hf; omega

/-- **The front dropped**: no front, the position the next row. -/
theorem It.none (h : It id m0 En p fl g) (hp : fl = 2 ∨ (g 36).toNat ≤ (g 35).toNat)
    (he : ∀ j ∈ [37, 38, 39, 40, 41, 42], g' j = g j) : It id m0 En p 2 g' := by
  have hpos := h.pos hp
  obtain ⟨ν, ok, pk, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at he
  obtain ⟨e37, e38, e39, e40, -, -⟩ := he
  refine ⟨ν, ⟨ok.pE, fun _ => by rw [e37]; exact hpos, fun h => absurd rfl h, fun h => ?_, fun h1 h2 => ?_⟩,
    by rwa [e38, e39, e40], fun h => absurd rfl h⟩
  · rw [e37]; rw [e38] at h; exact ok.done h
  · rw [e37]; rw [e38] at h1; rw [e37] at h2; exact ok.runs h1 h2

/-- **A slot needs a row**: while its scalars left are not zero, a row of the window is left. -/
theorem QH.row_left {n : Nat} {values : Array E} {r : E} {base k0 j : Nat} {d : MachineData}
    (h : QH n id values r base m0 k0 j fl g d) : k0 + j < n := by
  have := h.left; have := h.more; have := h.sl.sz; omega

/-- The rows done: no front and the peek done is not a state a slot needing a row reaches. -/
theorem QH.not_done {n : Nat} {values : Array E} {r : E} {base k0 j : Nat} {d : MachineData}
    (h : QH n id values r base m0 k0 j fl g d) (hp : fl = 2 ∨ (g 36).toNat ≤ (g 35).toNat)
    (h2 : (g 38).toNat = 2) : False := by
  have hl := h.row_left
  have hpos := h.it.pos hp
  obtain ⟨ν, ok, -, -⟩ := h.it
  have := ok.done h2
  omega

end

/-! ## A half's facts through an edge -/

public section

/-- The ghosts of a slot's half. -/
@[expose] def sG : List Nat := [17, 25, 26, 32, 33, 43, 44, 45, 46, 112, 113]

/-- **A half's facts through an edge** that keeps the slot's ghosts, the rows done and staged, and the
iterator. -/
theorem QH.keep {n : Nat} {id : List (Nat × Nat)} {values : Array E} {r : E} {base : Nat} {m0 : MachineData}
    {k0 j fl fl' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : QH n id values r base m0 k0 j fl g d)
    (he : ∀ i ∈ sG, g' i = g i) (hd : Done values r id base m0 k0 d')
    (hs : Staged values r id g (base + k0) j d') (hit : It id m0 (base + n) (base + k0 + j) fl' g') :
    QH n id values r base m0 k0 j fl' g' d' := by
  have e : ∀ i ∈ sG, g' i = g i := he
  simp only [sG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e17, e25, e26, e32, e33, e43, e44, e45, e46, e112, e113⟩ := e
  obtain ⟨b1, ⟨lt, a, sz, left, next⟩, hl, hm, stg, -, -, -⟩ := h
  refine ⟨b1.congr fun i hi => ?_, ⟨lt, by rw [e43]; exact a, by rw [e44]; exact sz, by rw [e33, e44]; exact left,
    by rw [e32, e43, e44]; exact next⟩, by rw [e45, e44]; exact hl, by rw [e45]; exact hm,
    by rw [e46, e17]; exact stg, hd, by unfold Staged; rw [e17]; exact hs, hit⟩
  simp only [b1G, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact e25
  · exact e26
  · exact e112
  · exact e113

end

/-! ## Flags -/

public section

theorem flag_merge (x y : BitVec 64) : flag (BinOp.apply .merge .W8 x y) = y.toNat % 256 := by
  show (x.replaceLow (low .W8 y)).toNat % 256 = _
  rw [ProverAsm.Commit.X64.Merkle.toNat_replaceLow8, toNat_low]
  simp only [Width.bits]
  omega

theorem flag_lit {c : Nat} (hc : c < 256) : flag (BitVec.ofNat 64 c) = c := by
  unfold flag; rw [BitVec.toNat_ofNat]; omega

/-- A byte compared to `c`. -/
theorem eq8_lit (x : BitVec 64) {c : Nat} (hc : c < 256) :
    CmpOp.apply .eq .W8 x (BitVec.ofNat 64 c) = decide (flag x = c) := by
  simp only [CmpOp.apply]
  by_cases h : flag x = c
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, toNat_low]
    unfold flag at h
    simp only [Width.bits, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [toNat_low, toNat_low] at this
    unfold flag at h
    simp only [Width.bits, BitVec.toNat_ofNat] at this
    omega

/-- A byte's low bit clear. -/
theorem and8_one (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (flag x % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply]
  have e : (low .W8 (ext .W8 (low .W8 x &&& low .W8 (BitVec.ofNat 64 1)))).toNat = flag x % 2 := by
    rw [toNat_low]
    simp only [ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, toNat_low, BitVec.toNat_ofNat, flag]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  by_cases h : flag x % 2 = 0
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [e, h, toNat_low]; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [e, toNat_low] at this
    exact h (by simpa using this)

end

/-! ## Scalars in memory -/

public section

theorem esBytes_append (xs ys : List E) :
    (xs ++ ys).flatMap E.toBytes = xs.flatMap E.toBytes ++ ys.flatMap E.toBytes := List.flatMap_append

/-- **Scalars, then more after them.** -/
theorem esAt_append {d : DataMem} {a : BitVec 64} {xs ys : List E} (h : EsAt d a xs)
    (hy : EsAt d (a + BitVec.ofNat 64 (24 * xs.length)) ys) (hnw : NoWrap a (24 * (xs.length + ys.length))) :
    EsAt d a (xs ++ ys) := by
  refine ⟨by simpa [Nat.mul_add] using hnw, fun j hj => ?_⟩
  simp only [esBytes_append, List.length_append, LayoutTables.esBytes_length] at hj ⊢
  by_cases hj1 : j < 24 * xs.length
  · rw [List.getElem_append_left (by rw [LayoutTables.esBytes_length]; omega)]
    exact h.2 j (by rw [LayoutTables.esBytes_length]; omega)
  · rw [List.getElem_append_right (by rw [LayoutTables.esBytes_length]; omega)]
    have := hy.2 (j - 24 * xs.length) (by rw [LayoutTables.esBytes_length]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * xs.length + (j - 24 * xs.length) = j by omega] at this
    rw [this]
    simp only [LayoutTables.esBytes_length]

/-- Scalars whose bytes a change of memory missed. -/
theorem esAt_keep {d d' : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs)
    (hk : ∀ i < 24 * xs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    EsAt d' a xs :=
  ⟨h.1, fun i hi => by
    rw [hk i (by rw [LayoutTables.esBytes_length] at hi; exact hi)]
    exact h.2 i hi⟩

theorem esAt_nil (d : DataMem) (a : BitVec 64) : EsAt d a [] :=
  ⟨by unfold NoWrap; have := a.isLt; simp; omega, fun i hi => by simp at hi⟩

end

end ProverAsm.Bus.X64.FoldWindow

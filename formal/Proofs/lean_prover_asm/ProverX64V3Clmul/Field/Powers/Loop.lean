module

public import ProverX64V3Clmul.Field.Powers.Facts
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `powers`' loop (x86-64)

The loop's cuts: `hC` (its head, `c` elements written), `aC` (before the first `vpshufb`, element
`c` written, the unreduced product's qwords ghosts 31 to 36), `bC` (before the second, `d0` and
`d1` reduced, ghosts 37 and 38). The heap the loop has written is `Hh e`: the first `c + e`
elements.

- `edgeH`: from the head to `aC`; the grow path is unreachable (`c < n`, the capacity).
- `edgeA`: from `aC` to `bC`.
- `edgeB`: from `bC` to the head with `c + 1`, the accumulator `x^(c+1)` (`toE_mul`), or the exit.
-/

namespace ProverX64V3Clmul.Field.Powers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE ProverAsm.Runtime
open LeanVM.Parameters ProverX64V3Clmul.Field.FieldPowers

@[expose] public section

/-- The outer memory: the runtime's, and `malloc`'s stack below the frame. -/
def Out (S : Nat) (σ : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 (S + powersFrame)) S a

/-- The elements written: `c + e`. -/
def Hh (e : Nat) (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (g 21) (24 * ((g 28).toNat + e)) a

/-- The accumulator and `x`, from the ghosts. -/
abbrev pG (g : Nat → BitVec 64) : F192 := f192Of g 25 26 27
abbrev xG (g : Nat → BitVec 64) : F192 := f192Of g 22 23 24

/-- At the head. -/
def PH [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt S σ m0 (g 21) d ∧ g 21 ≠ 0 ∧ Iter x m0 g d 0

/-- Before the first `vpshufb`: the unreduced product's qwords. -/
def PA [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt S σ m0 (g 21) d ∧ g 21 ≠ 0 ∧ Iter x m0 g d 1 ∧
    let u := mulUnreduced (pG g) (xG g)
    g 31 = lo64 u.d0 ∧ g 32 = lo64 u.d1 ∧ g 33 = hi64 u.d0 ∧ g 34 = hi64 u.d1 ∧
      g 35 = lo64 u.d2 ∧ g 36 = hi64 u.d2

/-- Before the second `vpshufb`: the product's limbs `c0`, `c1`, and `d2`'s qwords. -/
def PB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt S σ m0 (g 21) d ∧ g 21 ≠ 0 ∧ Iter x m0 g d 1 ∧
    let u := mulUnreduced (pG g) (xG g)
    g 37 = (mul (pG g) (xG g)).c0 ∧ g 38 = (mul (pG g) (xG g)).c1 ∧ g 35 = lo64 u.d2 ∧
      g 36 = hi64 u.d2

end

public section

/-! ## The regions of the loop's cuts -/

/-- The loop's cuts' regions. -/
theorem regions_loop {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} :
    (c.env g d ret).regions = [(g 17, 168), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 24),
      (g 18, 8), (g 19, 4), (g 20, 16), (g 30, 24)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]

theorem edgeOkF_writes {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.2

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha : a ≠ j := h (a, v) List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from beq_false_of_ne (Ne.symm ha)]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

section
variable [Kraken.Labels]

/-- A ghost an edge does not give keeps its value. -/
theorem gOf_keep {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) {env : Env} :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_none h, Option.getD_none, Sym.eval]

/-- A ghost an edge gives: its value in the source's environment. -/
theorem gOf_given {σ : List (Nat × Sym)} {j : Nat} {v : Sym} (h : σ.lookup j = some v) {env : Env} :
    gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

omit [Kraken.Labels] in
/-- An `F192`'s limbs where memory is the same. -/
theorem F192At.of_same {d d' : DataMem} {a : BitVec 64} {e : F192} (h : F192At d a e)
    (hs : ∀ t < 24, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    F192At d' a e := by
  have hw : ∀ (o : Nat) (w : BitVec 64), o + 8 ≤ 24 → KeccakF.WordAt d (a + BitVec.ofNat 64 o) w →
      KeccakF.WordAt d' (a + BitVec.ofNat 64 o) w := fun o w ho hw' i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    have := hw' i (by simpa using hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rw [hs _ (by omega)]
    exact this
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := hw 0 e.c0 (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact hw 8 e.c1 (by decide) h1
  · exact hw 16 e.c2 (by decide) h2

end
end

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {x : F192} {m0 : MachineData}

/-- Memory since `malloc` after a step that keeps mapped memory and the direction flag and writes
only on the stack, at `out` or in the block. -/
theorem Mal.step {buf : BitVec 64} {d d' : MachineData} (h : Mal rt S σ m0 buf d)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → Frame m0 a ∨ InRange (reg m0 .rdi) 24 a ∨ InRange buf (24 * nOf m0) a) :
    Mal rt S σ m0 buf d' := by
  obtain ⟨h1, h2, m1, m2, σ', h3, h4, h5, h6, h7, hk2, hs2, hdf2⟩ := h
  exact ⟨h1, h2, m1, m2, σ', h3, h4, h5, h6, h7, hk2.trans hk,
    (hs2.trans hs).mono fun a h ↦ h.elim id (hW a), hdf.trans hdf2⟩

omit [Kraken.Labels] in
/-- The elements where memory is the same. -/
theorem Elems.of_same {d d' : DataMem} {buf : BitVec 64} {c : Nat} (h : Elems x d buf c)
    (hs : ∀ j < c, ∀ t < 24, d'.get? (buf + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t) =
      d.get? (buf + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t)) : Elems x d' buf c :=
  fun j hj ↦ by
    obtain ⟨e, he, hx⟩ := h j hj
    exact ⟨e, he.of_same (hs j hj), hx⟩

/-- The frame's region in the loop's cuts: region 0's first 160 bytes. -/
theorem frame_toNat (hpre : PowersPre rt S σ x m0) {g : Nat → BitVec 64}
    (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0) :
    (g 17).toNat = (rspOf m0).toNat - powersFrame ∧ powersFrame ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨⟨hS, hr8, -⟩, -⟩ := hpre.rt
  refine ⟨?_, by unfold powersFrame at *; omega, hr8⟩
  rw [← h17]
  unfold powersFrame at *
  have : (g 17 + BitVec.ofNat 64 160).toNat = (rspOf m0).toNat := by rw [h17]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have := (g 17).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The bounds of a cut**: the 16-aligned locals and `G_SPILL`, given the frame's and
`G_SPILL`'s bases. -/
theorem bounds_of (hpre : PowersPre rt S σ x m0) {env : Env} {g : Nat → BitVec 64}
    (hb0 : env.base 0 = g 17) (hb5 : env.base 5 = g 20)
    (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0) (h20 : g 20 = addrOf spillLabel) :
    ∀ q ∈ frameBounds, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h17', hge, hr8⟩ := frame_toNat hpre h17
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [h64] at hr8
  have hs := hpre.rsp16
  have hl := hpre.spill16
  have and15 : ∀ v : BitVec 64, (v &&& BitVec.ofNat 64 15).toNat = v.toNat % 16 := fun v ↦ by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hfr : ∀ o : Nat, o % 16 = 8 → o < 160 →
      ((Sym.bin .and .W64 (.ptr 0 (o : Int)) (.lit 15)).eval env).toNat < 1 := by
    intro o ho hlt
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb0, BitVec.ofInt_natCast, and15]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), h17', h64]
    unfold powersFrame at *
    omega
  intro q hq
  simp only [frameBounds, alignFact, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hfr 40 rfl (by decide)
  · exact hfr 56 rfl (by decide)
  · exact hfr 72 rfl (by decide)
  · exact hfr 88 rfl (by decide)
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb5, h20]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show (16 - 1 : Nat) = 15 from rfl,
      and15]
    omega

/-- **The bounds of the loop's cuts**. -/
theorem bounds_loop (hpre : PowersPre rt S σ x m0) {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)])
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0) (h20 : g 20 = addrOf spillLabel) :
    ∀ q ∈ frameBounds, (q.1.eval (c.env g d ret)).toNat < q.2 :=
  bounds_of hpre (by simp [Env.base, regions_loop hrs]) (by simp [Env.base, regions_loop hrs])
    h17 h20

/-- **The bounds of the cuts before the loop**. -/
theorem bounds_base (hpre : PowersPre rt S σ x m0) {c : Cut} (hrs : c.rs = baseRs)
    {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0) (h20 : g 20 = addrOf spillLabel) :
    ∀ q ∈ frameBounds, (q.1.eval (c.env g d ret)).toNat < q.2 :=
  bounds_of hpre (by simp [Env.base, Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs])
    (by simp [Env.base, Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]) h17 h20

omit [Kraken.Labels] in
/-- A walk's writes in `lim0`'s or `limE`'s ranges of a loop cut: on the frame or in region 6. -/
theorem inLim_loop {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} {a : BitVec 64}
    (h : ∃ p ∈ limE, ∃ b sz, (c.env g d ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 160) ∨
      ((g 30).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 24) := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  rw [regions_loop hrs] at hb
  simp only [limE, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inl ⟨by simpa using h1, by simpa using h2⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inr ⟨by simpa using h1, by simpa using h2⟩

omit [Kraken.Labels] in
/-- A walk's writes in `lim0`'s ranges of a loop cut: on the frame. -/
theorem inLim0_loop {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} {a : BitVec 64}
    (h : ∃ p ∈ lim0, ∃ b sz, (c.env g d ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    (g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 160 := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  rw [regions_loop hrs] at hb
  simp only [lim0, List.mem_singleton] at hp
  subst hp
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨by simpa using h1, by simpa using h2⟩

omit [Kraken.Labels] in
/-- A walk's writes in `limO`'s ranges of a loop cut: on the frame or at `out`. -/
theorem inLimO_loop {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} {a : BitVec 64}
    (h : ∃ p ∈ limO, ∃ b sz, (c.env g d ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 160) ∨ InRange (g Reg64.rdi.idx) 24 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  rw [regions_loop hrs] at hb
  simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inl ⟨by simpa using h1, by simpa using h2⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    refine .inr ?_
    unfold InRange
    simp only [Nat.add_zero] at h1 h2
    rw [BitVec.toNat_sub]
    have := a.isLt
    omega

omit [Kraken.Labels] in
/-- `lim0` is part of `limE`. -/
theorem inLim0_E {env : Env} {a : BitVec 64}
    (h : ∃ p ∈ lim0, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    ∃ p ∈ limE, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2 := by
  obtain ⟨p, hp, rest⟩ := h
  exact ⟨p, by simp only [lim0, List.mem_singleton] at hp; simp [limE, hp], rest⟩

end

/-! ## The edges -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {x : F192} {m0 : MachineData}

/-- The loop's alias: `buf + 24c` is region 6's base. -/
theorem alias_loop {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (h : g 30 = g 21 + g 29) :
    ∀ q ∈ ([(.bin .add .W64 bufS (.var 29), 6, 0)] : List (Sym × Nat × Int)),
      q.1.eval (c.env g d ret) = (c.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb : (c.env g d ret).base 6 = g 30 := by simp [Env.base, regions_loop hrs]
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb, h]
  simp [Sym.eval, BinOp.apply, bufS, Cut.env, Env.ofMachine]

/-- **Memory after a walk that writes the frame or `out`**: what `malloc` did and the elements
stay. -/
theorem loop_mem (hpre : PowersPre rt S σ x m0) {g : Nat → BitVec 64} {d d' : MachineData}
    {e : Nat} (hmal : Mal rt S σ m0 (g 21) d) (hne : g 21 ≠ 0) (hit : Iter x m0 g d e) (he : e ≤ 1)
    (h17 : g 17 + BitVec.ofNat 64 powersFrame = rspOf m0) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 160) ∨
      InRange (reg m0 .rdi) 24 a) :
    Mal rt S σ m0 (g 21) d' ∧ Elems x d'.dmem (g 21) ((g 28).toNat + e) := by
  obtain ⟨h17', -, hr8⟩ := frame_toNat hpre h17
  obtain ⟨hbnw, -⟩ := buf_mapped hmal hne
  have hbst := buf_apart hmal hne (stack_solid hpre)
  have hbo := buf_apart hmal hne (hpre.out.solid (by decide))
  have hont := hpre.out.2.1
  have hcn := hit.lt
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hst0 : (stackBase S m0).toNat = (rspOf m0).toNat - (S + powersFrame) := by
    have := hpre.rt.1.1
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega
  unfold Apart at hbst hbo
  unfold NoWrap at hbnw hont
  rw [hst0] at hbst
  unfold nOf at hcn hbnw hbst hbo
  rw [h64] at hbnw hont hr8
  have hfb : rspOf m0 - BitVec.ofNat 64 powersFrame = g 17 := by
    rw [← h17, BitVec.add_sub_cancel]
  refine ⟨hmal.step hk hdf hso fun a h ↦ ?_, fun j hj ↦ ?_⟩
  · rcases hW a h with ⟨h1, h2⟩ | h
    · left
      unfold Frame InRange
      rw [hfb, BitVec.toNat_sub, h64]
      unfold powersFrame
      omega
    · exact .inr (.inl h)
  · obtain ⟨el, hel, hx⟩ := hit.elems j hj
    refine ⟨el, hel.of_same fun t ht ↦ hso _ fun h ↦ ?_, hx⟩
    have ha : (g 21 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t).toNat =
        (g 21).toNat + 24 * j + t := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64]
      omega
    rcases hW _ h with ⟨h1, h2⟩ | h
    · rw [ha] at h1 h2
      unfold powersFrame at *
      omega
    · unfold InRange at h
      rw [BitVec.toNat_sub, ha, h64] at h
      omega

/-- **Element `j`'s region is fresh at the head**: in the block, so apart from the frame, `out`,
`x` and the labels, and the runtime's or not memory at the entry. -/
theorem elem_fresh (hpre : PowersPre rt S σ x m0) {buf : BitVec 64} {d : MachineData}
    (hmal : Mal rt S σ m0 buf d) (hne : buf ≠ 0) {g' : Nat → BitVec 64} (hlab : Labs g')
    (h17 : g' 17 + BitVec.ofNat 64 powersFrame = rspOf m0) (hdi : g' Reg64.rdi.idx = reg m0 .rdi)
    (hsi : g' Reg64.rsi.idx = reg m0 .rsi) {j : Nat} (hj : j < nOf m0)
    (h30 : g' 30 = buf + BitVec.ofNat 64 (24 * j)) :
    Fresh2 m0 d (Out S σ m0) hC g' 6 := by
  obtain ⟨hbnw, hbmap⟩ := buf_mapped hmal hne
  have hst := buf_apart hmal hne (stack_solid hpre)
  have hout := buf_apart hmal hne (hpre.out.solid (by decide))
  have hx := buf_apart hmal hne (hpre.xp.solid (by decide))
  have hgot := buf_apart hmal hne (got_solid hpre)
  have hone := buf_apart hmal hne (hpre.one.solid (by decide))
  have hsp := buf_apart hmal hne (hpre.spill.solid (by decide))
  obtain ⟨h17', -, hr8⟩ := frame_toNat hpre h17
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hst0 : (stackBase S m0).toNat = (rspOf m0).toNat - (S + powersFrame) := by
    have := hpre.rt.1.1
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega
  unfold NoWrap at hbnw
  unfold Apart at hst hout hx hgot hone hsp
  rw [hst0] at hst
  rw [h64] at hbnw hr8
  have hb : (g' 30).toNat = buf.toNat + 24 * j := by
    rw [h30, BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  rw [← hlab.got] at hgot
  rw [← hlab.one] at hone
  rw [← hlab.spill] at hsp
  rw [← hdi] at hout
  rw [← hsi] at hx
  intro r hr b n hbn
  have hrs : (hC.regions g')[r]? = (hC.rs[r]?).map fun p ↦ (g' p.1, p.2) := Cut.regions_get _ _ _
  have hlen : hC.rs.length = 7 := rfl
  obtain rfl : r = 6 := by
    by_contra hne6
    rw [hrs, List.getElem?_eq_none (by omega)] at hbn
    cases hbn
  simp only [hrs, show hC.rs[6]? = some (30, 24) from rfl, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hbn
  obtain ⟨rfl, rfl⟩ := hbn
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [hb, h64]; omega, fun r2 b2 n2 hr2 hb2 _ ↦ ?_,
    fun h ↦ absurd (by decide) h, fun _ i hi ↦ ?_⟩
  · have := hbmap (24 * j + i) (by omega)
    rwa [h30, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [Cut.regions_get] at hb2
    unfold Apart
    rw [hb]
    have : r2 < 6 := by
      by_contra h6
      rw [List.getElem?_eq_none (by omega)] at hb2
      cases hb2
    unfold nOf at *
    interval_cases r2 <;>
      simp only [show hC.rs = baseRs ++ [(30, 24)] from rfl, baseRs, List.cons_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2 <;> try omega
    · rw [h17']; unfold powersFrame at *; omega
  · have := buf_born hmal hne (i := 24 * j + i) (by omega)
    rw [h30, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this.imp_left .inl

/-- **A range the function only reads stays as at the entry**: solid, apart from the stack and
from `out`, so neither the frame, `malloc`, nor the loop writes it. -/
theorem mal_same (hpre : PowersPre rt S σ x m0) {buf : BitVec 64} {d : MachineData}
    (hmal : Mal rt S σ m0 buf d) (hne : buf ≠ 0) {a : BitVec 64} {n : Nat} (hs : Solid σ m0 a n)
    (hst : Apart (stackBase S m0) (S + powersFrame + 8) a n) (ho : Apart (reg m0 .rdi) 24 a n)
    {t : Nat} (ht : t < n) : d.dmem.get? (a + BitVec.ofNat 64 t) = m0.dmem.get? (a + BitVec.ofNat 64 t) := by
  have hb := buf_apart hmal hne hs
  have hbnw := (buf_mapped hmal hne).1
  have honw := hpre.out.2.1
  unfold NoWrap at hbnw honw
  unfold nOf at hbnw hb
  obtain ⟨-, -, m1, m2, σ', -, hr1, hso1, hk1, ⟨hpost, -⟩, -, hso2, -⟩ := hmal
  have hso12 := hpost.2.2.2.1
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  obtain ⟨⟨hS, hr8, -⟩, -⟩ := hpre.rt
  obtain ⟨-, hnw, hsi⟩ := id hs
  unfold NoWrap at hnw
  have hst0 : (stackBase S m0).toNat = (rspOf m0).toNat - (S + powersFrame) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega
  unfold Apart at hst ho hb
  rw [hst0] at hst
  rw [h64] at hnw hr8 hbnw honw
  have hat : (a + BitVec.ofNat 64 t).toNat = a.toNat + t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
  have hf : ¬ Frame m0 (a + BitVec.ofNat 64 t) := by
    unfold Frame InRange
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hat, BitVec.toNat_ofNat, h64]
    unfold powersFrame at *
    omega
  rw [hso2 _ fun h ↦ ?_, hso12 _ fun h ↦ ?_, hso1 _ hf]
  · rcases h with h | h | h | h
    · exact (hsi t ht).2 h
    · unfold scratch InRange at h
      rw [hr1, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, hat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, h64] at h
      unfold powersFrame at *
      omega
    · exact h
    · have := hk1 _ (hsi t ht).1
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  · rcases h with h | h | h
    · exact hf h
    · unfold InRange at h
      rw [BitVec.toNat_sub, hat, h64] at h
      omega
    · unfold InRange at h
      rw [BitVec.toNat_sub, hat, h64] at h
      unfold nOf at h
      omega

/-- `x`'s limbs after `malloc`. -/
theorem x_after (hpre : PowersPre rt S σ x m0) {buf : BitVec 64} {d : MachineData}
    (hmal : Mal rt S σ m0 buf d) (hne : buf ≠ 0) : F192At d.dmem (reg m0 .rsi) x :=
  hpre.x.of_same fun _ ht ↦ mal_same hpre hmal hne (hpre.xp.solid (by decide)) hpre.xp.2.2.1
    hpre.outX ht

omit [Host] in
/-- The ghosts `σA` gives. -/
theorem σA_keep {j : Nat} (hj : j < 31 ∨ 36 < j) : ∀ q ∈ σA, q.1 ≠ j := by
  intro q hq
  simp only [σA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- **From the head to the first `vpshufb`**: element `c` written, the product's qwords. -/
theorem edgeH (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 160 (Out S σ m0) (Hh 0) hC (PH rt S σ x m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k m0 160 (Out S σ m0) (Hh 1) aC (PA rt S σ x m0) g' st' (rtRel σ.own) ∧ g' 28 = g 28)
      st := by
  obtain ⟨hlab, hmal, hne, hit⟩ := hA.p
  refine At2.walk hp hA wH ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hw : writesWithin wH.S0 limE = true := edgeOkF_writes ok_wH.1
    have hso := hm.sameOutside_within hA.wf hw
    have hk := hm.kept_ro hA.wf
    have hkeep : ∀ j, j < 31 ∨ 36 < j → gOf σA (hC.envAt k g st.data) j = g j :=
      fun j hj ↦ gOf_keep (σA_keep hj)
    obtain ⟨h17', hge, hr8⟩ := frame_toNat hpre hA.fixed.base
    obtain ⟨hbnw, hbmap⟩ := buf_mapped hmal hne
    have hbst := buf_apart hmal hne (stack_solid hpre)
    have hcn := hit.lt
    have hn := hmal.2.1
    unfold NoWrap at hbnw
    unfold Apart stackBase at hbst
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hst0 : (rspOf m0 - BitVec.ofNat 64 (S + powersFrame)).toNat =
        (rspOf m0).toNat - (S + powersFrame) := by
      have := hpre.rt.1.1
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m0).isLt
      omega
    rw [hst0] at hbst
    unfold nOf at hcn hbnw hn hbst
    have hfb : rspOf m0 - BitVec.ofNat 64 powersFrame = g 17 := by
      show rspOf m0 - BitVec.ofNat 64 160 = g 17
      rw [← hA.fixed.base, BitVec.add_sub_cancel]
    have h29 : (g 29).toNat = 24 * (g 28).toNat := by
      rw [hit.off, BitVec.toNat_ofNat, h64]; omega
    rw [h64] at hbnw
    have h30 : (g 30).toNat = (g 21).toNat + 24 * (g 28).toNat := by
      rw [hit.base, BitVec.toNat_add, h29, h64]; omega
    -- The bytes the walk writes: the frame and element `c`.
    have hW : ∀ a : BitVec 64, (∃ p ∈ limE, ∃ b sz, (hC.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
        ((g 17).toNat ≤ a.toNat ∧ a.toNat < (g 17).toNat + 160) ∨
          ((g 30).toNat ≤ a.toNat ∧ a.toNat < (g 30).toNat + 24) := fun a h ↦ inLim_loop rfl h
    refine .done _ ⟨gOf σA (hC.envAt k g st.data), ?_, hkeep 28 (by omega)⟩
    refine hA.nextF (H' := Hh 1) (P' := PA rt S σ x m0) (B := aC) hm hpc ok_wH.1
      (fresh2_none (Nat.le_of_eq rfl)) ?_ ?_ ?_ ?_
    · exact alias_loop rfl (by rw [hkeep 30 (by omega), hkeep 21 (by omega), hkeep 29 (by omega)]; exact hit.base)
    · exact bounds_loop hpre rfl (by rw [hkeep 17 (by omega)]; exact hA.fixed.base)
        (by rw [hkeep 20 (by omega)]; exact hlab.spill)
    · intro a h
      rcases h with ⟨q, hq, hrest⟩ | h
      · simp only [hC, limE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wH.2.1 ⟨_, by simp [hC], hrest⟩)
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wH.2.1 ⟨_, by simp [lim0], hrest⟩)
        · right
          obtain ⟨b, sz, hb, h1, h2⟩ := hrest
          rw [show (hC.envAt k g st.data).regions = _ from regions_loop (c := hC.toCut) rfl] at hb
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          unfold Hh InRange
          rw [hkeep 21 (by omega), hkeep 28 (by omega), BitVec.toNat_sub]
          simp only [Nat.add_zero] at h1 h2
          omega
      · right
        unfold Hh InRange at h ⊢
        rw [hkeep 21 (by omega), hkeep 28 (by omega)]
        omega
    · have hvars : (hC.envAt k g st.data).vars = g := rfl
      have hpx : pG (gOf σA (hC.envAt k g st.data)) = pOf (hC.envAt k g st.data) := by
        simp only [pG, pOf, f192Of_eq, hvars, hkeep 25 (by omega), hkeep 26 (by omega),
          hkeep 27 (by omega)]
      have hxx : xG (gOf σA (hC.envAt k g st.data)) = xOf (hC.envAt k g st.data) := by
        simp only [xG, xOf, f192Of_eq, hvars, hkeep 22 (by omega), hkeep 23 (by omega),
          hkeep 24 (by omega)]
      -- The bytes the walk leaves: element `c` at region 6, the rest outside the frame.
      have hreg : (hC.envAt k g st.data).regions = _ := regions_loop (c := hC.toCut) rfl
      have hb6 : (hC.envAt k g st.data).regions[6]? = some (g 30, 24) := by rw [hreg]; rfl
      have hf0 : ∀ i < 8, findWrite 6 (0 + i) wH.S0.mem = some (.var 25, i) := by
        rw [ok_wH.2.2]; decide
      have hf8 : ∀ i < 8, findWrite 6 (8 + i) wH.S0.mem = some (.var 26, i) := by
        rw [ok_wH.2.2]; decide
      have hf16 : ∀ i < 8, findWrite 6 (16 + i) wH.S0.mem = some (.var 27, i) := by
        rw [ok_wH.2.2]; decide
      have helt : F192At st'.data.dmem (g 30) (f192Of g 25 26 27) := by
        rw [f192Of_eq]
        refine ⟨?_, hm.bytesAt_write (n := 8) hb6 (by omega) hf8,
          hm.bytesAt_write (n := 8) hb6 (by omega) hf16⟩
        have := hm.bytesAt_write (n := 8) hb6 (o := 0) (by omega) hf0
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      have hout : ∀ j < (g 28).toNat, ∀ t < 24,
          st'.data.dmem.get? (g 21 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t) =
            st.data.dmem.get? (g 21 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t) := by
        intro j hj t ht
        refine hso _ fun h ↦ ?_
        have ha : (g 21 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 t).toNat =
            (g 21).toNat + 24 * j + t := by
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64]
          omega
        rcases hW _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [ha] at h1 h2
        · unfold powersFrame at *; omega
        · omega
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hkeep 18 (by omega)]; exact hlab.got
      · rw [hkeep 19 (by omega)]; exact hlab.one
      · rw [hkeep 20 (by omega)]; exact hlab.spill
      · rw [hkeep 21 (by omega)]
        refine hmal.step hk hm.df hso fun a h ↦ ?_
        rcases hW a h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          unfold Frame InRange
          rw [hfb, BitVec.toNat_sub, h64]
          unfold powersFrame
          omega
        · right; right
          unfold InRange
          rw [BitVec.toNat_sub, h64]
          unfold nOf
          omega
      · rw [hkeep 21 (by omega)]; exact hne
      · rw [hkeep 28 (by omega)]; exact hit.lt
      · rw [hkeep 29 (by omega), hkeep 28 (by omega)]; exact hit.off
      · rw [hkeep 30 (by omega), hkeep 21 (by omega), hkeep 29 (by omega)]; exact hit.base
      · rw [← hit.xs]; simp only [f192Of_eq, hkeep 22 (by omega), hkeep 23 (by omega),
          hkeep 24 (by omega)]
      · rw [hkeep 28 (by omega), ← hit.acc]; simp only [f192Of_eq, hkeep 25 (by omega),
          hkeep 26 (by omega), hkeep 27 (by omega)]
      · rw [hkeep 21 (by omega), hkeep 28 (by omega)]
        intro j hj
        rcases Nat.lt_or_ge j (g 28).toNat with hj' | hj'
        · obtain ⟨e, he, hx⟩ := hit.elems j (by omega)
          exact ⟨e, he.of_same (hout j hj'), hx⟩
        · obtain rfl : j = (g 28).toNat := by omega
          refine ⟨f192Of g 25 26 27, ?_, hit.acc⟩
          rw [← hit.off, ← hit.base]
          exact helt
      · simp only [hpx, hxx]
        exact ⟨gOf_given rfl |>.trans (eval_d0T_lo _), gOf_given rfl |>.trans (eval_d1T_lo _),
          gOf_given rfl |>.trans (eval_d0T_hi _), gOf_given rfl |>.trans (eval_d1T_hi _),
          gOf_given rfl |>.trans (eval_d2T_lo _), gOf_given rfl |>.trans (eval_d2T_hi _)⟩
  · -- The grow path: the index is the capacity `n`, but `c < n`.
    exfalso
    have hc1 : ((SBool.cmp .eq .W64 (.var 28) (.var 3)).not).eval (hC.envAt k g st.data) = false :=
      hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc1
    have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
    have := hit.lt
    unfold nOf at this
    rw [show (hC.envAt k g st.data).vars = g from rfl, h3] at hc1
    rw [hc1] at this
    omega

omit [Host] in
/-- The ghosts `σB` gives. -/
theorem σB_keep {j : Nat} (hj : j < 37 ∨ 38 < j) : ∀ q ∈ σB, q.1 ≠ j := by
  intro q hq
  simp only [σB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp only <;> omega

/-- **From the first `vpshufb` to the second**: `d0`, `d1` reduced. -/
theorem edgeA (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 160 (Out S σ m0) (Hh 1) aC (PA rt S σ x m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k m0 160 (Out S σ m0) (Hh 1) bC (PB rt S σ x m0) g' st' (rtRel σ.own) ∧ g' 28 = g 28)
      st := by
  obtain ⟨hlab, hmal, hne, hit, hl⟩ := hA.p
  dsimp only at hl
  obtain ⟨h31, h32, h33, h34, h35, h36⟩ := hl
  refine At2.walk hp hA wA ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hw : writesWithin wA.S0 lim0 = true := edgeOkF_writes ok_wA.1
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hkeep : ∀ j, j < 37 ∨ 38 < j → gOf σB (aC.envAt k g st.data) j = g j :=
    fun j hj ↦ gOf_keep (σB_keep hj)
  have hvars : (aC.envAt k g st.data).vars = g := rfl
  obtain ⟨hmal', hel⟩ := loop_mem hpre hmal hne hit le_rfl hA.fixed.base hk hm.df hso fun a h ↦
    .inl (inLim0_loop (c := aC.toCut) rfl h)
  refine .done _ ⟨gOf σB (aC.envAt k g st.data), ?_, hkeep 28 (by omega)⟩
  refine hA.nextF (H' := Hh 1) (P' := PB rt S σ x m0) (B := bC) hm hpc ok_wA.1
    (fresh2_none (Nat.le_of_eq rfl)) ?_ ?_ ?_ ?_
  · exact alias_loop rfl (by rw [hkeep 30 (by omega), hkeep 21 (by omega), hkeep 29 (by omega)]; exact hit.base)
  · exact bounds_loop hpre rfl (by rw [hkeep 17 (by omega)]; exact hA.fixed.base)
      (by rw [hkeep 20 (by omega)]; exact hlab.spill)
  · intro a h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wA.2 h)
    · right
      unfold Hh at h ⊢
      rw [hkeep 21 (by omega), hkeep 28 (by omega)]
      exact h
  · have hpg : pG (gOf σB (aC.envAt k g st.data)) = pG g := by
      simp only [pG, f192Of_eq, hkeep 25 (by omega), hkeep 26 (by omega), hkeep 27 (by omega)]
    have hxg : xG (gOf σB (aC.envAt k g st.data)) = xG g := by
      simp only [xG, f192Of_eq, hkeep 22 (by omega), hkeep 23 (by omega), hkeep 24 (by omega)]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hkeep 18 (by omega)]; exact hlab.got
    · rw [hkeep 19 (by omega)]; exact hlab.one
    · rw [hkeep 20 (by omega)]; exact hlab.spill
    · rw [hkeep 21 (by omega)]; exact hmal'
    · rw [hkeep 21 (by omega)]; exact hne
    · rw [hkeep 28 (by omega)]; exact hit.lt
    · rw [hkeep 29 (by omega), hkeep 28 (by omega)]; exact hit.off
    · rw [hkeep 30 (by omega), hkeep 21 (by omega), hkeep 29 (by omega)]; exact hit.base
    · rw [← hit.xs]; simp only [f192Of_eq, hkeep 22 (by omega), hkeep 23 (by omega),
        hkeep 24 (by omega)]
    · rw [hkeep 28 (by omega), ← hit.acc]; simp only [f192Of_eq, hkeep 25 (by omega),
        hkeep 26 (by omega), hkeep 27 (by omega)]
    · rw [hkeep 21 (by omega), hkeep 28 (by omega)]; exact hel
    · simp only [hpg, hxg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [gOf_given rfl, show cT 0 (.var 31) (.var 33) = cT 0 (.var (31 + 0)) (.var (33 + 0)) from rfl,
          eval_cT _ (by decide), hvars, h31, h33]
        simp only [mul, F192Unreduced.reduce_eq, ProverAsm.Field.reduce]
      · rw [gOf_given rfl, show cT 1 (.var 32) (.var 34) = cT 1 (.var (31 + 1)) (.var (33 + 1)) from rfl,
          eval_cT _ (by decide), hvars, h32, h34]
        simp only [mul, F192Unreduced.reduce_eq, ProverAsm.Field.reduce]
      · rw [hkeep 35 (by omega)]; exact h35
      · rw [hkeep 36 (by omega)]; exact h36

omit [Host] in
/-- The ghosts `σH` gives. -/
theorem σH_keep {j : Nat} (hj : j < 25 ∨ 30 < j) : ∀ q ∈ σH, q.1 ≠ j := by
  intro q hq
  simp only [σH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The return: `powers`' postcondition. -/
@[expose] def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PowersPost rt S σ x m0 st.data

/-- **From the second `vpshufb`**: the product reduced, the accumulator `x^(c+1)`; back to the
head, or the return once `c + 1 = n`. -/
theorem edgeB (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 160 (Out S σ m0) (Hh 1) bC (PB rt S σ x m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ x m0 st' ∨
      ∃ g', At2 k m0 160 (Out S σ m0) (Hh 0) hC (PH rt S σ x m0) g' st' (rtRel σ.own) ∧
        nOf m0 - (g' 28).toNat < nOf m0 - (g 28).toNat) st := by
  obtain ⟨hlab, hmal, hne, hit, hl⟩ := hA.p
  dsimp only at hl
  obtain ⟨h37, h38, h35, h36⟩ := hl
  refine At2.walk hp hA wB ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The return, `c + 1 = n`.
    have hvars : (bC.envAt k g st.data).vars = g := rfl
    have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
    have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
    have hc1 : ((SBool.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 28) (.lit 1))).eval
        (bC.envAt k g st.data)) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hvars, h3,
      beq_iff_eq] at hc1
    have hcn := hit.lt
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hn1 : (g 28).toNat + 1 = nOf m0 := by
      unfold nOf at hcn ⊢
      rw [hc1, BitVec.toNat_add, BitVec.toNat_ofNat, h64]
      rw [hc1, BitVec.toNat_add, BitVec.toNat_ofNat, h64] at hcn
      have := (g 28).isLt
      omega
    obtain ⟨h1, h2, h3', -⟩ := hA.exit hm hpc (lim := limO) ok_wB.2.2.1
    have hw : writesWithin wB.S0 limO = true := by
      have := ok_wB.2.2.1
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hso := hm.sameOutside_within hA.wf hw
    have hk := hm.kept_ro hA.wf
    obtain ⟨hmal', hel⟩ := loop_mem hpre hmal hne hit le_rfl hA.fixed.base hk hm.df hso fun a h ↦ by
      rw [← hdi]; exact inLimO_loop (c := bC.toCut) rfl h
    have hreg : (bC.envAt k g st.data).regions = _ := regions_loop (c := bC.toCut) rfl
    have hb1 : (bC.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      rw [hreg, hdi]; rfl
    have hmem := ok_wB.2.2.2
    have hf0 : ∀ i < 8, findWrite 1 (0 + i) wB.S0.mem = some (nS, i) := by rw [hmem]; decide
    have hf8 : ∀ i < 8, findWrite 1 (8 + i) wB.S0.mem = some (bufS, i) := by rw [hmem]; decide
    have hf16 : ∀ i < 8, findWrite 1 (16 + i) wB.S0.mem = some (i1S, i) := by rw [hmem]; decide
    have hw0 := hm.bytesAt_write (n := 8) hb1 (o := 0) (by omega) hf0
    have hw8 := hm.bytesAt_write (n := 8) hb1 (o := 8) (by omega) hf8
    have hw16 := hm.bytesAt_write (n := 8) hb1 (o := 16) (by omega) hf16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw0
    have e0 : nS.eval (bC.envAt k g st.data) = reg m0 .rdx := by
      simp only [nS, Sym.eval, hvars]
      exact hA.fixed.regs .rdx
    have e8 : bufS.eval (bC.envAt k g st.data) = g 21 := by simp only [bufS, Sym.eval, hvars]
    have e16 : i1S.eval (bC.envAt k g st.data) = reg m0 .rdx := by
      simp only [i1S, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, hc1]
    rw [e0] at hw0
    rw [e8] at hw8
    rw [e16] at hw16
    obtain ⟨hn0, hnb, m1, m2, σ', r1, r2, r3, r4, r5, r6, r7, hdf⟩ := hmal'
    refine .done _ (.inl ⟨h1, h2, h3', hdf, g 21, hw0, hw8, hw16,
      fun j hj ↦ hel j (by unfold nOf at hn1; omega),
      .inr ⟨hn0, hne, m1, m2, σ', r1, r2, r3, r4, r5, r6, r7⟩⟩)
  · -- Back to the head with `c + 1 < n`.
    have hvars : (bC.envAt k g st.data).vars = g := rfl
    have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
    have hcn := hit.lt
    have hn := hmal.2.1
    unfold nOf at hcn hn
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hc1 : ((SBool.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 28) (.lit 1))).eval
        (bC.envAt k g st.data)) = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hvars, h3,
      beq_eq_false_iff_ne] at hc1
    have hi1 : (g 28 + 1#64).toNat = (g 28).toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
    have hlt : (g 28).toNat + 1 < (reg m0 .rdx).toNat := by
      have : (reg m0 .rdx).toNat ≠ (g 28 + 1#64).toNat := fun h ↦ hc1 (BitVec.eq_of_toNat_eq h)
      omega
    have hw : writesWithin wB.S1 lim0 = true := edgeOkF_writes ok_wB.1
    have hso := hm.sameOutside_within hA.wf hw
    have hk := hm.kept_ro hA.wf
    have hkeep : ∀ j, j < 25 ∨ 30 < j → gOf σH (bC.envAt k g st.data) j = g j :=
      fun j hj ↦ gOf_keep (σH_keep hj)
    have hg28 : gOf σH (bC.envAt k g st.data) 28 = g 28 + 1#64 := by
      rw [gOf_given rfl]
      simp only [i1S, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have hg29 : gOf σH (bC.envAt k g st.data) 29 = BitVec.ofNat 64 (24 * ((g 28).toNat + 1)) := by
      rw [gOf_given rfl]
      simp only [i24S, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, hit.off]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64]
      omega
    have hg30 : gOf σH (bC.envAt k g st.data) 30 =
        g 21 + BitVec.ofNat 64 (24 * ((g 28).toNat + 1)) := by
      rw [← hg29, gOf_given rfl, gOf_given rfl]
      simp only [bufS, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have hpg : pG (gOf σH (bC.envAt k g st.data)) = mul (pG g) (xG g) := by
      rw [pG, f192Of_eq, gOf_given rfl, gOf_given rfl, gOf_given rfl, eval_c2T]
      simp only [Sym.eval, hvars, h37, h38, h35, h36]
      rw [show mul (pG g) (xG g) = ⟨(mul (pG g) (xG g)).c0, (mul (pG g) (xG g)).c1,
        (mul (pG g) (xG g)).c2⟩ from rfl]
      simp only [mul, F192Unreduced.reduce_eq, ProverAsm.Field.reduce]
    obtain ⟨hmal', hel⟩ := loop_mem hpre hmal hne hit le_rfl hA.fixed.base hk hm.df hso fun a h ↦
      .inl (inLim0_loop (c := bC.toCut) rfl h)
    have hlab' : Labs (gOf σH (bC.envAt k g st.data)) :=
      ⟨by rw [hkeep 18 (by omega)]; exact hlab.got, by rw [hkeep 19 (by omega)]; exact hlab.one,
        by rw [hkeep 20 (by omega)]; exact hlab.spill⟩
    refine .done _ (.inr ⟨gOf σH (bC.envAt k g st.data), ?_, by rw [hg28, hi1]; unfold nOf; omega⟩)
    refine hA.nextF (H' := Hh 0) (P' := PH rt S σ x m0) (B := hC) hm hpc ok_wB.1
      (elem_fresh hpre hmal' hne hlab' (by rw [hkeep 17 (by omega)]; exact hA.fixed.base)
        (by rw [hkeep _ (by decide)]; exact hA.fixed.regs .rdi)
        (by rw [hkeep _ (by decide)]; exact hA.fixed.regs .rsi) (j := (g 28).toNat + 1)
        (by unfold nOf; omega) hg30) ?_ ?_ ?_ ?_
    · exact alias_loop rfl (by rw [hg30, hkeep 21 (by omega), hg29])
    · exact bounds_loop hpre rfl (by rw [hkeep 17 (by omega)]; exact hA.fixed.base)
        hlab'.spill
    · intro a h
      rcases h with h | h
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wB.2.1 h)
      · right
        unfold Hh at h ⊢
        rw [hkeep 21 (by omega), hg28, hi1]
        exact h
    · refine ⟨hlab', by rw [hkeep 21 (by omega)]; exact hmal', by rw [hkeep 21 (by omega)]; exact hne,
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [hg28, hi1]; unfold nOf; omega
      · rw [hg29, hg28, hi1]
      · rw [hg30, hkeep 21 (by omega), hg29]
      · rw [← hit.xs]; simp only [f192Of_eq, hkeep 22 (by omega), hkeep 23 (by omega),
          hkeep 24 (by omega)]
      · rw [show f192Of (gOf σH (bC.envAt k g st.data)) 25 26 27 = pG (gOf σH (bC.envAt k g st.data))
          from rfl, hpg, toE_mul, hg28, hi1, pow_succ, ← hit.acc, ← hit.xs]
      · rw [hkeep 21 (by omega), hg28, hi1]; exact hel

/-! ## The loop -/

/-- The loop's cuts: the head, then before each `vpshufb`. -/
def nodeL : Nat → Cut2
  | 1 => aC
  | 2 => bC
  | _ => hC

/-- The elements the loop has written at each cut. -/
def heapL : Nat → (Nat → BitVec 64) → BitVec 64 → Prop
  | 1 => Hh 1
  | 2 => Hh 1
  | _ => Hh 0

/-- The facts at each cut. -/
def factL [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (x : F192) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 1 => PA rt S σ x m0
  | 2 => PB rt S σ x m0
  | _ => PH rt S σ x m0

/-- The measure: three cuts per element left. -/
def μL (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  3 * (nOf m0 - (g 28).toNat) + match j with
    | 1 => 1
    | 2 => 0
    | _ => 2

/-- **The loop**: from the head, the return with `powers`' postcondition. -/
theorem loop_spec (hpre : PowersPre rt S σ x m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 160 (Out S σ m0) (Hh 0) hC (PH rt S σ x m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done rt S σ x m0) st := by
  refine Cfg.spec2 nodeL heapL (factL rt S σ x m0) (μL m0) (fun j g st h ↦ ?_) (j := 0) hA
  have hlt : ∀ {g : Nat → BitVec 64} {d : MachineData}, factL rt S σ x m0 j g d →
      (g 28).toNat < nOf m0 := fun {g d} h ↦ by
    match j, h with
    | 1, h => exact h.2.2.2.1.lt
    | 2, h => exact h.2.2.2.1.lt
    | 0, h => exact h.2.2.2.lt
    | _ + 3, h => exact h.2.2.2.lt
  have hc := hlt h.p
  match j, h with
  | 1, h =>
    exact (edgeA hpre hp h).mono fun _ ⟨g', h', h28⟩ ↦ .inr ⟨2, g', h', by
      simp only [μL, h28]; omega⟩
  | 2, h =>
    exact (edgeB hpre hp h).mono fun _ h' ↦ h'.imp id fun ⟨g', h', hμ⟩ ↦ ⟨0, g', h', by
      simp only [μL]; omega⟩
  | 0, h =>
    exact (edgeH hpre hp h).mono fun _ ⟨g', h', h28⟩ ↦ .inr ⟨1, g', h', by
      simp only [μL, h28]; omega⟩
  | _ + 3, h =>
    exact (edgeH hpre hp h).mono fun _ ⟨g', h', h28⟩ ↦ .inr ⟨1, g', h', by
      simp only [μL, h28]; omega⟩

end

end ProverX64V3Clmul.Field.Powers

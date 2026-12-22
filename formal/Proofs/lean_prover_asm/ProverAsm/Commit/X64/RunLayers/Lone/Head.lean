module

public import ProverAsm.Commit.X64.RunLayers.Lone.Inv
public import ProverAsm.Commit.X64.RunLayers.Lone.Twiddle
public import ProverAsm.Commit.X64.RunLayers.Lone.Stop

/-!
# The lone-layer closure: from the twiddle to the loops

From `c22` (`twiddle`'s result in ghost `29`) the closure checks the block's bounds, copies the
block from the source when there is one (`memcpy`, to `c45`), and enters the mul loop (`c109`,
twiddle nonzero) or the add loop (`c239`); it returns at once when `half = 0`, or when `n = 0` on
the add path; the failed bounds checks panic.

From `c22` on, the block is outer memory (`OutB`): `memcpy` and the loops write it, and it is no
region of the cuts but the loops' vectors, which are born there. It is also the cuts' heap (`HB`),
so that the loops' writes stay covered. `c22_at` moves `c22` there, keeping the fact that the block
is as at the entry (`P22B`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4

set_option Elab.async false

@[expose] public section

/-! ## The executor's arithmetic at 64 bits -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp [BinOp.apply, low, ext]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

theorem and64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by
  simp [BinOp.apply, low, ext]

theorem shr64 (x : BitVec 64) (s : Nat) (hs : s < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 s) = x >>> s := by
  have h8 : (BitVec.setWidth Width.W8.bits (BitVec.ofNat 64 s)).toNat = s := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s < 2 ^ 8)]
  have h63 : s &&& 63 = s := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.setWidth_eq]
  rw [h8, h63]
  rfl

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

theorem ult64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

/-- The difference of two words, in numbers. -/
theorem ofNat_sub {x y : Nat} (h : x ≤ y) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 y - BitVec.ofNat 64 x = BitVec.ofNat 64 (y - x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y - x < 2 ^ 64 by omega)]
  omega

/-! ## The block as outer memory -/

/-- The outer memory from `c22` on: the stack below the frame and the block. -/
def OutB (S : Nat) (a : LoneArgs) (m0 : MachineData) (x : BitVec 64) : Prop :=
  Out 296 S m0 x ∨ InRange a.blk (8 * a.be) x

/-- The heap from `c22` on: the block. -/
abbrev HB (a : LoneArgs) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ x => InRange a.blk (8 * a.be) x

/-- The closure's ends: the return with `LonePost`, or a stop entry. -/
def Fin [Host] (S : Nat) (a : LoneArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LonePost S a m0 st.data) ∨ AtStop st

/-! ## The measure

From `c22` on, the closure's cuts go down in a measure: `c22`, then `c45`, then the row pairs in
order, each at the positions of its cuts. A row pair's measure is the row pairs from it on (ghost
`30` its index), times a width `W = 4n + 8` above every position, less its position. The positions:
`c109` and `c239` `0` (a row's head); `c125` `1 + c` and the add loop's cuts `1 + c`, with `c` the lanes
done (in ghosts `48`, `71`, `74`, `81`); the row tail's cuts `n + 2` to `n + 5`. -/

/-- The measure's width per row pair, above every position. -/
def Wd (a : LoneArgs) : Nat := 4 * a.n + 8

/-- **The measure at a cut of row pair `g 30`** at position `p`. -/
def rowM (a : LoneArgs) (g : Nat → BitVec 64) (p : Nat) : Nat :=
  (a.half - (g 30).toNat) * Wd a + (Wd a - 1 - p)

/-- A row pair's measure, below `c45`'s. -/
theorem rowM_lt (a : LoneArgs) (g : Nat → BitVec 64) (p : Nat) :
    rowM a g p < (a.half + 1) * Wd a := by
  have := Nat.mul_le_mul_right (Wd a) (Nat.sub_le a.half (g 30).toNat)
  have : 0 < Wd a := by unfold Wd; omega
  unfold rowM
  rw [Nat.add_one_mul]
  omega

/-- **On in a row pair.** -/
theorem rowM_same {a : LoneArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h30 : g' 30 = g 30)
    (hp : p < p') (hW : p ≤ a.n + 5) : rowM a g' p' < rowM a g p := by
  unfold rowM Wd at *
  rw [h30]
  omega

/-- **The next row pair.** -/
theorem rowM_next {a : LoneArgs} {g g' : Nat → BitVec 64} {j : Nat}
    (h30 : g 30 = BitVec.ofNat 64 j) (h30' : g' 30 = BitVec.ofNat 64 (j + 1)) (hj : j < a.half)
    (hh : a.half < 2 ^ 64) (p p' : Nat) : rowM a g' p' < rowM a g p := by
  have : 0 < Wd a := by unfold Wd; omega
  unfold rowM
  rw [h30, h30', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), show a.half - j = a.half - (j + 1) + 1 by omega, Nat.add_one_mul]
  omega

/-- The measure at a row's head (`c109`, `c239`). -/
def μHead (a : LoneArgs) (g : Nat → BitVec 64) : Nat := rowM a g 0

/-- The measure at `c125`: `c` lanes done (ghost `48`). -/
def μ125 (a : LoneArgs) (g : Nat → BitVec 64) : Nat := rowM a g (1 + (g 48).toNat)

/-- The measure at the row tail's cut `i` of four (`c168`, `c180`, `c203`, `c211`). -/
def μTail (a : LoneArgs) (i : Nat) (g : Nat → BitVec 64) : Nat := rowM a g (a.n + 2 + i)

/-- The measure at `c265`: `16 (n / 16) - c` lanes left of the sixteen-lane part (ghost `71`). -/
def μ265 (a : LoneArgs) (g : Nat → BitVec 64) : Nat :=
  rowM a g (1 + 16 * (a.n / 16) - (g 71).toNat)

/-- The measure at `c294`: `c - 16 (n / 16)` lanes since the sixteen-lane part (ghost `74`). -/
def μ294 (a : LoneArgs) (g : Nat → BitVec 64) : Nat :=
  rowM a g (1 + 16 * (a.n / 16) + (g 74).toNat)

/-- The measure at `c311`: `c - 4 (n / 4)` lanes since the four-lane part (ghost `81`). -/
def μ311 (a : LoneArgs) (g : Nat → BitVec 64) : Nat :=
  rowM a g (1 + 4 * (a.n / 4) + (g 81).toNat)

/-- **A cut's facts and a bound on its ghosts**, from a cut with the facts and the bound together. -/
theorem At2.split [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {R : (Nat → BitVec 64) → Prop} {st : MachineState}
    (h : ∃ g', At2 k m0 fsz Out H B (fun g d => Q g d ∧ R g) g' st) :
    ∃ g', At2 k m0 fsz Out H B Q g' st ∧ R g' :=
  let ⟨g', hA⟩ := h
  ⟨g', ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p.1⟩, hA.p.2⟩

/-- No pair of rows or no lane: every pair done. -/
theorem Rows.of_empty {a : LoneArgs} {d0 d : DataMem} {j c : Nat} (h : a.half = 0 ∨ a.n = 0) :
    Rows a d0 d j c := fun r hr l hl => by omega

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **A cut with more outer memory and heap**, its regions apart from the new outer memory. -/
theorem At2.widen {fsz : Nat} {Out Out' : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st) (hO : ∀ x, Out x → Out' x) (hH : ∀ x, H g x → H' g x)
    (hP : P' g st.data)
    (hout : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∉ A.born → ∀ i < n,
      ¬Out' (b + BitVec.ofNat 64 i)) :
    At2 k m0 fsz Out' H' A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept,
    hA.frame.mono fun x hx => hx.imp id fun h => h.imp (hH x) fun h => h.imp (hO x) id, hout,
    fun r hr b n hb i hi => (hA.born r hr b n hb i hi).imp (hO _) id, hP⟩

/-- **No byte of `R13`'s regions is outer memory** from `c22` on. -/
theorem R13_outB (h : LonePre S a m0) (hS : 400 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R13 a m0)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬OutB S a m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom 296 (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  rintro (ho | hb)
  · rw [out_iff hS0 hS] at ho
    exact above h hS (R13_cases hr) hi rfl ho.1 ho.2
  · rw [inRange_iff hnw] at hb
    rcases R13_cases hr with hx | hx | hx
    · obtain ⟨hnw', -, -, hap⟩ := offs_ok h _ hx
      dsimp only at hnw' hap
      unfold Apart at hap
      rw [toNat_add_ofNat _ _ (by omega)] at hb
      omega
    · cases hx
      rw [toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hb
      omega
    · cases hx
      rw [toNat_add_ofNat _ _ (by omega)] at hb
      omega

/-- At `c22` with the block as at the entry. -/
def P22B (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P22 S a m0 g d ∧
    ∀ i < 8 * a.be, d.dmem.get? (a.blk + BitVec.ofNat 64 i) = m0.dmem.get? (a.blk + BitVec.ofNat 64 i)

/-- The regions of a cut whose ghosts are `G11`'s, from the entry's frame. -/
theorem R_of {B : Cut2} (hB : B.rs = rs13) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} (h : LonePre S a m0)
    (hA : At2 k m0 48 Out H B P g st) (hG : G11 a m0 g) : B.regions g = R13 a m0 :=
  rs13_R hB hA.fixed.base_eq ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG

/-- **`c22` from `c11`'s step**, the block outer memory and the heap. -/
theorem c22_at (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 296 S m0) NoH c22 (P22 S a m0) g st) :
    At2 k m0 48 (OutB S a m0) (HB a) c22 (P22B S a m0) g st := by
  have hR := R_of rfl h hA hA.p.1.2
  refine At2.widen hA (fun x hx => .inl hx) (fun x hx => hx.elim) ⟨hA.p, blk_same h hS hA hR rfl⟩
    fun r b n hr _ i hi => R13_outB h hS (by rw [← hR]; exact hr) hi

/-! ## A cut's loads -/

/-- The words of the captures a cut with `R13`'s regions reads. -/
theorem vals13 (h : LonePre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R13 a m0) (hb : LoneBase S a m0 d) :
    (Sym.load 7 0 8).eval (B.env g d ret) = BitVec.ofNat 64 a.be ∧
    (Sym.load 9 0 8).eval (B.env g d ret) = BitVec.ofNat 64 a.half ∧
    (Sym.load 10 0 8).eval (B.env g d ret) = BitVec.ofNat 64 a.n ∧
    (Sym.load 8 0 8).eval (B.env g d ret) = (a.src.map (·.1)).getD 0 ∧
    (Sym.load 1 24 8).eval (B.env g d ret) = a.pBe ∧
    (Sym.load 1 40 8).eval (B.env g d ret) = a.bufPtr ∧
    (Sym.load 1 48 8).eval (B.env g d ret) = BitVec.ofNat 64 a.bufLen := by
  have h0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  refine ⟨load_cell h hR hb (x := (a.pBe, 8)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [LoneArgs.cells]),
    load_cell h hR hb (x := (a.pHalf, 8)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [LoneArgs.cells]),
    load_cell h hR hb (x := (a.pN, 8)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [LoneArgs.cells]),
    load_cell h hR hb (x := (a.pSrc, 16)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [LoneArgs.cells]),
    load_cell h hR hb (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [LoneArgs.cells]),
    load_cell h hR hb (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [LoneArgs.cells]),
    load_cell h hR hb (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [LoneArgs.cells])⟩

/-- The source's length, when there is one. -/
theorem srcLen13 (h : LonePre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R13 a m0) (hb : LoneBase S a m0 d) {p : BitVec 64}
    {len : Nat} (hs : a.src = some (p, len)) :
    (Sym.load 8 8 8).eval (B.env g d ret) = BitVec.ofNat 64 len :=
  load_cell h hR hb (x := (a.pSrc, 16)) (by simp [offs]) rfl (by omega)
    (by simp [LoneArgs.cells, hs])


/-! ## The leaves into the loops -/

/-- The aliases of the captures' words, at a cut whose first regions are `R13`'s. -/
theorem cellAl_ok (h : LonePre S a m0) {B : Cut} {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} (hR : ∀ r < 13, (B.regions g)[r]? = (R13 a m0)[r]?)
    (hb : LoneBase S a m0 d) :
    ∀ q ∈ cellAl, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
    List.nil_append] at hq
  have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      wordOf d.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb (x := (a.env, 72)) (by simp [offs]) ho hv
  have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
      o + 8 ≤ 16 → wordOf d.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine alias_load rfl (by rw [hR] <;> first | rfl | decide)
      (by rw [hR] <;> first | rfl | decide) ?_
  iterate 6 exact hwe _ _ (by simp [LoneArgs.cells]) (by omega)
  iterate 2 exact hwg _ _ (by simp [LoneArgs.cells]) (by omega)

/-- The cuts' ghosts below `29` kept by an edge. -/
theorem G11_of {g g' : Nat → BitVec 64} (hG : G11 a m0 g) (hlow : ∀ j < 29, g' j = g j) :
    G11 a m0 g' := by
  obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24⟩ := hG
  exact ⟨⟨(hlow 18 (by omega)).trans g18, (hlow 19 (by omega)).trans g19,
    (hlow 20 (by omega)).trans g20, (hlow 21 (by omega)).trans g21, (hlow 22 (by omega)).trans g22,
    (hlow 25 (by omega)).trans g25, (hlow 26 (by omega)).trans g26, (hlow 27 (by omega)).trans g27,
    (hlow 28 (by omega)).trans g28⟩, (hlow 23 (by omega)).trans g23, (hlow 24 (by omega)).trans g24⟩

/-- **A leaf into a row head** (`c109` or `c239`, `R13`'s regions and the captures' aliases) from a
cut with `R13`'s regions: the leaf writes only the frames. -/
theorem to_head (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hR : A.regions g = R13 a m0)
    (hb : LoneBase S a m0 st.data) (hG : G11 a m0 g) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 296))
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) (hBrs : B.rs = rs13)
    (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : LoneBase S a m0 st'.data →
      (∀ i < 8 * a.be, st'.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
        st.data.dmem.get? (a.blk + BitVec.ofNat 64 i)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  rw [offStack_iff hS0] at hbo
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hscr : ∀ x, InLim (A.envAt k g st.data) lim x → scratch m0 S x := fun x hx =>
    scr_of_inLim h hS (by show (A.regions g)[0]? = _; rw [hR]; rfl)
      (.inl (by show (A.regions g)[4]? = _; rw [hR]; rfl)) hl hx
  have hb' := base_step hb rfl rfl hA.wf hm hw fun x hx => .inr (hscr x hx)
  have hsame : ∀ i < 8 * a.be, st'.data.dmem.get? (a.blk + BitVec.ofNat 64 i) =
      st.data.dmem.get? (a.blk + BitVec.ofNat 64 i) := fun i hi => by
    refine hm.sameOutside_within hA.wf hw _ fun hx => ?_
    have := hscr _ hx
    rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hG' := G11_of hG hlow
  have hR' : B.regions (gOf σ (A.envAt k g st.data)) = R13 a m0 :=
    rs13_R hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
      ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
  exact ⟨_, hA.nextF hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (by rw [hBal]; exact cellAl_ok h (fun r _ => by rw [hR']) hb')
    (by rw [hBbd]; exact bnds_ok h hS (base_of hR' 4) (base_of hR' 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) .inr)
    (hQ hb' hsame)⟩

/-! ## The leaves that end the closure -/

/-- The writes of a leaf at a cut whose regions `0` and `4` are the frames, in the frames: on the
stack. -/
theorem lim_frames (h : LonePre S a m0) (hS : 400 ≤ S) {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h4 : E.regions[4]? = some (fBase 296 m0, 296)) :
    ∀ lim : List (Nat × Nat × Nat), (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 296)) →
      ∀ x, InLim E lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
  fun _ hl _ hx => .inr (scr_of_inLim h hS h0 (.inl h4) hl hx)

/-- **A `ret` leaf**, every pair of rows done, the leaf's writes in the block or on the stack:
`LonePost`. -/
theorem ret_fin {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out' H' A P g st) (hb : LoneBase S a m0 st.data) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk 48 A.toCut Sy (.var 16) lim = true)
    (hl : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hrows : Rows a m0.dmem st'.data.dmem a.half 0) : Fin S a m0 st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hw : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hb' := base_step hb rfl rfl hA.wf hm hw hl
  exact .inl ⟨h1, h2, Rows.post hrows, hb'.2, h3, hb'.1⟩

/-- **A leaf at a panic block** of a cut whose region `4` is the frame, RSP 8 into it. -/
theorem stop_fin4 (hp : Placed code k) {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out' H' A P g st) (h4 : (A.regions g)[4]? = some (fBase 296 m0, 296))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {i ret : Nat}
    {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) (hpc : st'.pc = Host.addrOf (k + i))
    (hrsp : Sy.reg .rsp = some (.ptr 4 8)) : Eventually (step1 Host.exe) (Fin S a m0) st' :=
  (At2.stop hA hm hp hw hl hpc hrsp (b := fBase 296 m0) (n := 296) h4 (by decide)
    (by decide)).mono fun _ h => .inr h

/-- **A leaf at a panic block** of a cut with `R13`'s regions, RSP 8 into the frame. -/
theorem stop_fin (hp : Placed code k) {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out' H' A P g st) (hR : A.regions g = R13 a m0) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {i ret : Nat} {cs : List (SBool × Bool)}
    {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) (hpc : st'.pc = Host.addrOf (k + i))
    (hrsp : Sy.reg .rsp = some (.ptr 4 8)) : Eventually (step1 Host.exe) (Fin S a m0) st' :=
  stop_fin4 hp hA (by rw [hR]; rfl) hm hw hl hpc hrsp

end

end

end ProverAsm.Commit.X64.RunLayers.Lone

module

public import ProverAsm.Commit.X64.StandardTablesExecPart0
public import ProverAsm.Commit.X64.StandardTablesExecPart1
public import ProverAsm.Commit.X64.StandardTablesExecPart2

/-!
# `standard`'s tables' loop: a row's state

Row `i` of the tables is three tables of 256 span sums (`tW dim i`), part `t` over the row's entries
`1 + 8 t ..` (`partW dim i t`), at most eight. The code builds them in a buffer of 6144 bytes at `440(%rsp)`, word
`256 t + x` the sum over the bits of `x`, then copies the buffer to word `768 i` of the tables' block `T`.

- `xp ws x n`: the XOR of the first `n` of `ws` where bit `j` of `x` is set; `spanW_eq_xp`: the span sum is
  `xp` of all;
- `tW_getD`, `partW_getD`, `part_word`: the tables' words, a part's entries, a part's entry in the vector;
- `Buf`: the buffer's words below `u`;
- `TRow`: what holds along row `i`: the tables' block (`TabSt`), the frame words the loop keeps, the vector, the
  rows below `i` copied;
- `TRow.same`, `TRow.frame`, `TRow.store`: across a block that writes nothing, writes frame words below the
  buffer, writes one word of the buffer.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Commit.X64

/-! ## Span sums -/

@[expose] public section

/-- Entry `j` of `ws` where bit `j` of `x` is set, else zero. -/
def sw (ws : List (BitVec 64)) (x j : Nat) : BitVec 64 := if x.testBit j then ws.getD j 0 else 0

/-- The XOR of the first `n` of `sw ws x`. -/
def xp (ws : List (BitVec 64)) (x n : Nat) : BitVec 64 := (List.range n).foldl (fun a j => a ^^^ sw ws x j) 0

end

public section

theorem xp_zero (ws : List (BitVec 64)) (x : Nat) : xp ws x 0 = 0 := rfl

theorem xp_succ (ws : List (BitVec 64)) (x n : Nat) : xp ws x (n + 1) = xp ws x n ^^^ sw ws x n := by
  simp [xp, List.range_succ, List.foldl_append]

/-- **A span sum is the XOR of all its masked entries.** -/
theorem spanW_eq_xp (ws : List (BitVec 64)) (x : Nat) : spanW ws x = xp ws x ws.length := by
  unfold spanW xp
  congr 1
  funext a j
  unfold sw
  split <;> simp

theorem length_partW (dim i t : Nat) : (partW dim i t).length = min 8 (dim - i - 1 - 8 * t) := by
  simp [partW, length_evW]
  omega

/-- Entry `j` of part `t` of row `i` is the row's entry `1 + 8 t + j`. -/
theorem partW_getD {dim i t j : Nat} (hj : j < (partW dim i t).length) :
    (partW dim i t).getD j 0 = (evW dim i).getD (1 + 8 * t + j) 0 := by
  rw [length_partW] at hj
  have hl := length_evW dim i
  simp only [partW, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left (by omega)]
  congr 2
  omega

/-- **Word `256 t + x` of row `i`'s tables** is the span sum of part `t` over `x`. -/
theorem tW_getD {dim i t x : Nat} (ht : t < 3) (hx : x < 256) :
    (tW dim i).getD (256 * t + x) 0 = spanW (partW dim i t) x := by
  have h := getD_flatMap_rows (fun t => (List.range 256).map fun x => spanW (partW dim i t) x) (0 : BitVec 64) 3 t x
    ht (by simpa using hx)
  have hs : ((List.range t).map fun t => ((List.range 256).map fun x => spanW (partW dim i t) x).length).sum =
      256 * t := by
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  rw [hs] at h
  rw [tW, h]
  simp [List.getD_eq_getElem?_getD, hx]

theorem spanW_nil (x : Nat) : spanW [] x = 0 := rfl

end

/-! ## Counts, frame words, lanes -/

@[expose] public section

/-- Row `i`'s first entry in the vector `P`. -/
def rowP (P : BitVec 64) (dim i : Nat) : BitVec 64 := P + BitVec.ofNat 64 (8 * aOf dim i)

/-- Row `i`'s entries past its first. -/
def tL (dim i : Nat) : Nat := dim - i - 1

/-- Part 0's entries of a row with `L` entries past its first. -/
def c0 (L : Nat) : Nat := min 8 L
/-- Part 1's. -/
def c1 (L : Nat) : Nat := min 16 L - min 8 L
/-- Part 2's. -/
def c2 (L : Nat) : Nat := min 24 L - min 16 L

/-- `n` rounded down to a multiple of four: the entries a 4-wide loop takes. -/
def q4 (n : Nat) : Nat := n / 4 * 4

/-- The frame words a row sets before its tables (`b58`). -/
def rsOffs : List Nat := [160, 168, 240, 248, 256]

/-- Their values: the row's length, in words and bytes, the vector's entries past the row, `L`, `i`. -/
def rsVals (dim i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (dim - i), BitVec.ofNat 64 (8 * (dim - i)), BitVec.ofNat 64 (nOf dim - aOf dim (i + 1)),
    BitVec.ofNat 64 (tL dim i), BitVec.ofNat 64 i]

/-- Part 1's frame words that `b60` sets. -/
def s1Offs : List Nat := [16, 176]

/-- Their values: part 1's entries, in words, and in bytes less one word. -/
def s1Vals (L : Nat) : List (BitVec 64) := [BitVec.ofNat 64 (c1 L), BitVec.ofNat 64 (8 * c1 L - 8)]

/-- Part 2's frame words that `b60` sets. -/
def s2Offs : List Nat := [48, 112, 96, 264]

/-- Their values: part 2's entries, in words and in bytes less one word, its first entry, its 4-wide entries. -/
def s2Vals (P : BitVec 64) (dim i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (c2 (tL dim i)), BitVec.ofNat 64 (8 * c2 (tL dim i) - 8),
    rowP P dim i + BitVec.ofNat 64 (8 + 8 * min 16 (tL dim i)), BitVec.ofNat 64 (q4 (c2 (tL dim i)))]

/-- The environment of a block that writes word `u` of the buffer: the frame below the buffer, the word. -/
def slotEnv [Kraken.Labels] (m0 d : MachineData) (u : Nat) : Env :=
  Env.ofMachine d [(frameLo m0, 448), (fbase m0 + BitVec.ofNat 64 (440 + 8 * u), 8)]

/-- The XOR of YMM1's four lanes. -/
def X4 (d : MachineData) : BitVec 64 :=
  (lane64 (d.zmms.get512 .mm1) 0 ^^^ lane64 (d.zmms.get512 .mm1) 2) ^^^
    (lane64 (d.zmms.get512 .mm1) 1 ^^^ lane64 (d.zmms.get512 .mm1) 3)

end

public section

theorem length_partW0 (dim i : Nat) : (partW dim i 0).length = c0 (tL dim i) := by
  rw [length_partW]; simp only [c0, tL]; omega

theorem length_partW1 (dim i : Nat) : (partW dim i 1).length = c1 (tL dim i) := by
  rw [length_partW]; simp only [c1, tL]; omega

theorem length_partW2 (dim i : Nat) : (partW dim i 2).length = c2 (tL dim i) := by
  rw [length_partW]; simp only [c2, tL]; omega

theorem ptr_add (R : BitVec 64) (a b : Nat) :
    BitVec.ofNat 64 a + (R + BitVec.ofNat 64 b) = R + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_comm, addr_add, Nat.add_comm]

theorem ptr_eq_iff (R : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    R + BitVec.ofNat 64 a = R + BitVec.ofNat 64 b ↔ a = b := by
  rw [BitVec.add_right_inj R]
  exact ofNat_eq_iff ha hb

theorem ptr_beq (R : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (R + BitVec.ofNat 64 a == R + BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ptr_eq_iff R ha hb, not_false_eq_true]

theorem ofInt_neg (o : Nat) (h0 : 0 < o) (ho : o < 2 ^ 64) :
    BitVec.ofInt 64 (-(o : Int)) = BitVec.ofNat 64 (2 ^ 64 - o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

/-- A word in region `r` at `o`. -/
theorem load_at [Kraken.Labels] {env : Env} {r o : Nat} {a x : BitVec 64} (hb : env.base r = a)
    (h : W env.mem0 (a + BitVec.ofNat 64 o) x) : env.load r o 8 = x :=
  NativeRustcProverX64.Transcript.Sample.load_slot fun i hi => by rw [hb, ← addr_add]; exact h i hi

theorem and63 {c : Nat} (hc : c < 64) : BitVec.ofNat 64 63 &&& BitVec.ofNat 64 c = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (63 : Nat) < 2 ^ 64 by omega), Nat.and_comm, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **Lane `j` of a 4-wide loop's load**: word `j` where bit `c` of `X` is set, YMM0's lane `X`, YMM2's `c`, YMM11's
`63`. -/
theorem sel4_eval [Kraken.Labels] {env : Env} {j c : Nat} {X : BitVec 64} (hx : lane64 (env.zmms .mm0) j = X)
    (hc : lane64 (env.zmms .mm2) j = BitVec.ofNat 64 c) (hc64 : c < 64)
    (hm : lane64 (env.zmms .mm11) j = BitVec.ofNat 64 63) :
    (sel4 j).eval env = if X.getLsbD c then env.load 0 (8 * j) 8 else 0 := by
  have hlt : (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 64) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    exact decide_eq_true (by rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  have hsc : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
    simp only [shiftCount, shiftMask, toNat_low]
    show (BitVec.ofNat 64 c).toNat % 2 ^ 8 &&& 63 = c
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [sel4, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64]
  rw [hx, hm, hc, and63 hc64]
  simp only [hlt, ↓reduceIte, hsc]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 63) = 63 from rfl]
  simp [BitVec.msb_eq_getLsbD_last, BitVec.ushiftRight_eq]

/-- What `vpshufd $238` leaves of lane 1 is the lane. -/
theorem halves_eval [Kraken.Labels] (env : Env) (x : Sym) : (halves x).eval env = x.eval env := by
  simp only [halves, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  generalize x.eval env = y
  show (y.setWidth 32).setWidth 64 ||| BitVec.setWidth 64 (BitVec.setWidth 64 (y >>> shiftCount .W64 32#64) <<<
    shiftCount .W64 32#64) = y
  rw [show shiftCount .W64 32#64 = 32 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32 <;> simp [h, hi]
  rw [show 32 + (i - 32) = i by omega]
  simp [show i - 32 < 64 by omega, BitVec.getLsbD_eq_getElem hi]

/-- **The four lanes' XOR** as `b75`, `b98`, `b121` fold them. -/
theorem red4_eval [Kraken.Labels] {d : MachineData} {rs : List (BitVec 64 × Nat)} :
    red4.eval (Env.ofMachine d rs) = X4 d := by
  simp only [red4, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [halves_eval]
  rfl

/-- `S` with YMM11 and YMM12 their atoms. -/
theorem match_vk [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (h11 : env.zmms .mm11 = m.zmms.get512 .mm11) (h12 : env.zmms .mm12 = m.zmms.get512 .mm12) :
    Match env (vk S) m :=
  (hm.withVReg .mm11 (vecOk_vin' h11)).withVReg .mm12 (vecOk_vin' h12)

/-- A vector register a block leaves as its atoms keeps its lanes, in an environment of the machine's. -/
theorem lane_kept' [Kraken.Labels] {env : Env} {d d' : MachineData} {S : SState} {r : RegMm} (hm : Match env S d')
    (hz : env.zmms r = d.zmms.get512 r) (h : S.vreg r = some (mkLanes 8 (Sym.vreg r))) {j : Nat} (hj : j < 8) :
    lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j := by
  rw [hm.vregs r _ h j (show 64 * j < 512 by omega), vlaneAt_mkLanes]
  simp only [hj, ↓reduceIte]
  show lane64 (env.zmms r) j = _
  rw [hz]

theorem frameV_match [Kraken.Labels] {m0 d : MachineData} (h : rspOf d = fbase m0) (ret : BitVec 64 := 0) :
    Match (frameEnv m0 d ret) frameV d :=
  match_vk (frame_match h ret) rfl rfl

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}
  {B P T : BitVec 64}

theorem slot_wf (c : Env0 rt S σ0 dim m0) {d : MachineData} (ht : Traj rt S σ0 m0 σ d.dmem) {u : Nat}
    (hu : u < 768) : (slotEnv m0 d u).WF := by
  have hfr := c.frame_ok ht
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have := c.rsp
  have := c.hS
  unfold NoWrap at hfr
  refine Env.wf_of ⟨⟨fun j hj => hfr.1 j (by omega), show (frameLo m0).toNat + 448 ≤ 2 ^ 64 by omega⟩,
    ⟨fun j hj => ?_, ?_⟩, trivial⟩ ?_
  · show (d.dmem.get? (fbase m0 + BitVec.ofNat 64 (440 + 8 * u) + BitVec.ofNat 64 j)).isSome
    rw [addr_add, ← frame_addr]
    exact hfr.1 _ (by omega)
  · show (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)).toNat + 8 ≤ 2 ^ 64
    rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  · refine List.pairwise_pair.mpr ?_
    show (frameLo m0).toNat + 448 ≤ (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)).toNat ∨
      (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)).toNat + 8 ≤ (frameLo m0).toNat
    rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega

/-- Memory after a block whose writes are all in region 1, below `n`, of an environment whose region 1 is `n` bytes
at `a`. -/
theorem same_r1 {env : Env} {S' : SState} {d' : MachineData} {a : BitVec 64} {n : Nat}
    (hm : Match env S' d') (hwf : env.WFRo) (hb : env.regions[1]? = some (a, n)) (hnw : a.toNat + n ≤ 2 ^ 64)
    (h : S'.mem.all (fun w => w.r == 1 && w.off + w.n ≤ n) = true) : SameOutside env.mem0 d'.dmem (InRange a n) := by
  intro p hp
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ => hp ?_
  have := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨hr1, hle⟩ := this
  rw [hr1, hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [inRange_iff hnw]
  omega

theorem slot_match {d : MachineData} (hrsp : rspOf d = fbase m0) {r : Reg64} {o u x : Nat} (ho : 0 < o)
    (ho' : o < 2 ^ 32) (hr : reg d r = BitVec.ofNat 64 (8 * x)) (he : 440 + 8 * u = o + 8 * x) :
    Match (slotEnv m0 d u) (slotS r o) d :=
  match_vk (match_ofMachine (m := d) (regions := [(frameLo m0, 448), (fbase m0 + BitVec.ofNat 64 (440 + 8 * u), 8)])
    (sregions := [448, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := [(.bin .add .W64 (.ptr 0 8) (.reg r), 1, -(o : Int))]) ⟨rfl, rfl, trivial⟩
    ⟨hrsp.trans (by rw [fbase_eq]; rfl), trivial⟩ trivial trivial ⟨by
      show frameLo m0 + BitVec.ofInt 64 8 + reg d r = fbase m0 + BitVec.ofNat 64 (440 + 8 * u) + _
      rw [ofInt_neg o ho (by omega), hr, fbase_eq, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add,
        addr_add, addr_add]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, trivial⟩) rfl rfl

end

end

/-! ## Row `i` -/

@[expose] public section

/-- **The buffer's words below `u`**: word `v` of row `i`'s tables at `440 + 8 v` from the frame's base. -/
def Buf (d : DataMem) (m0 : MachineData) (dim i u : Nat) : Prop :=
  ∀ v < u, W d (fbase m0 + BitVec.ofNat 64 (440 + 8 * v)) ((tW dim i).getD v 0)

/-- The frame words the tables' loop keeps along a row. -/
def trOffs : List Nat := [8, 88, 120, 128, 200, 216, 224, 144, 152, 368, 376, 384, 392, 400, 408, 416, 424]

/-- Their values: the basis, the tables, the vector, its length, the result's address, the vector's length,
`dim - 1`, row `i`'s second entry and the one `12` words on, then lanes `4` and `63`. -/
def trVals (dim : Nat) (B P T out : BitVec 64) (i : Nat) : List (BitVec 64) :=
  [B, T, P, BitVec.ofNat 64 (nOf dim), out, BitVec.ofNat 64 (nOf dim), BitVec.ofNat 64 (dim - 1),
    rowP P dim i + BitVec.ofNat 64 8, rowP P dim i + BitVec.ofNat 64 104, BitVec.ofNat 64 4, BitVec.ofNat 64 4,
    BitVec.ofNat 64 4, BitVec.ofNat 64 4, BitVec.ofNat 64 63, BitVec.ofNat 64 63, BitVec.ofNat 64 63,
    BitVec.ofNat 64 63]

section
variable [Kraken.Labels]

/-- **Along row `i`** of the tables: the tables' block, the frame words `trOffs`, the vector scaled, the rows below
`i` copied. -/
structure TRow (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P T : BitVec 64) (i : Nat) (d : MachineData) : Prop extends TabSt rt S σ0 dim m0 σ B P T d where
  sl : Slots d.dmem m0 trOffs (trVals dim B P T (reg m0 .rdi) i)
  sc : Scaled d.dmem P dim dim 0
  tab : TablesIn d.dmem T dim i
  lt : i < dim

end

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}
  {B P T : BitVec 64}

omit [Kraken.Labels] in
/-- **Entry `j` of part `t` of row `i`** in the vector. -/
theorem part_word {d : DataMem} (h : Scaled d P dim dim 0) {i t j : Nat} (hi : i < dim)
    (hj : j < (partW dim i t).length) :
    W d (rowP P dim i + BitVec.ofNat 64 (8 + 64 * t + 8 * j)) ((partW dim i t).getD j 0) := by
  have hl := hj
  rw [length_partW] at hl
  have := h i (1 + 8 * t + j) hi (by omega)
  rw [scW, ite_eq_left (.inl hi), ← partW_getD hj] at this
  rw [rowP, addr_add]
  rwa [show 8 * aOf dim i + (8 + 64 * t + 8 * j) = 8 * (aOf dim i + (1 + 8 * t + j)) by ring]

/-- Two frame words, or a frame word and frame bytes, that do not overlap. -/
theorem frame_apart (c : Env0 rt S σ0 dim m0) {o o' n : Nat} (ho : o + 8 ≤ 6640) (ho' : o' + n ≤ 6640) (hn : 0 < n)
    (h : o + 8 ≤ o' ∨ o' + n ≤ o) :
    ∀ i < 8, ¬ InRange (fbase m0 + BitVec.ofNat 64 o') n (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hin
  have hf := c.fbase_toNat
  have := c.rsp
  have := c.hS
  rw [addr_add, inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega),
    Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- The frame's bytes below the buffer, `448` from its region's start, are the entry's stack. -/
theorem low_scratch (c : Env0 rt S σ0 dim m0) {p : BitVec 64} (hp : InRange (frameLo m0) 448 p) : scratch m0 S p := by
  have hlo := c.frameLo_toNat
  have hr := c.rsp
  have hS := c.hS
  rw [inRange_iff (by omega)] at hp
  exact scratch_of_sub hr.1 (by omega) (by omega)

/-- A frame word from the buffer on is none of the frame's first `448` bytes. -/
theorem low_out (c : Env0 rt S σ0 dim m0) {o : Nat} (ho : 440 ≤ o) (ho' : o + 8 ≤ 6640) :
    ∀ i < 8, ¬ InRange (frameLo m0) 448 (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hin
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have := c.rsp
  have := c.hS
  rw [addr_add, inRange_iff (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hin
  omega

omit [Kraken.Labels] in
theorem Slots.head {d : DataMem} {o : Nat} {os : List Nat} {x : BitVec 64} {xs : List (BitVec 64)}
    (h : Slots d m0 (o :: os) (x :: xs)) : W d (fbase m0 + BitVec.ofNat 64 o) x := h _ List.mem_cons_self

omit [Kraken.Labels] in
theorem Slots.tail {d : DataMem} {o : Nat} {os : List Nat} {x : BitVec 64} {xs : List (BitVec 64)}
    (h : Slots d m0 (o :: os) (x :: xs)) : Slots d m0 os xs := fun p hp => h p (List.mem_cons_of_mem _ hp)

omit [Kraken.Labels] in
theorem Buf.keep {d d' : DataMem} {R : BitVec 64 → Prop} {i u : Nat} (h : Buf d m0 dim i u) (hs : SameOutside d d' R)
    (hR : ∀ v < u, ∀ j < 8, ¬ R (fbase m0 + BitVec.ofNat 64 (440 + 8 * v) + BitVec.ofNat 64 j)) : Buf d' m0 dim i u :=
  fun v hv => W_keep (h v hv) hs (hR v hv)

omit [Kraken.Labels] in
theorem Buf.mono {d : DataMem} {i u u' : Nat} (h : Buf d m0 dim i u) (hu : u' ≤ u) : Buf d m0 dim i u' :=
  fun v hv => h v (by omega)

/-- **`TRow` across a block that writes no memory.** -/
theorem TRow.same {i : Nat} {d d' : MachineData} (h : TRow rt S σ0 dim m0 σ B P T i d) (hd : d'.dmem = d.dmem)
    (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) : TRow rt S σ0 dim m0 σ B P T i d' where
  rsp := hrsp
  traj := hd ▸ h.traj
  hdim := hd ▸ h.hdim
  pushed := hd ▸ h.pushed
  df := hdf.trans h.df
  blkB := h.blkB
  blkP := h.blkP
  blkT := h.blkT
  live := h.live
  sl := hd ▸ h.sl
  sc := hd ▸ h.sc
  tab := hd ▸ h.tab
  lt := h.lt

/-- **`TRow` across a block that writes frame words below the buffer**, none of `trOffs`' nor the dimension's; the
memory the same outside the frame's first `448` bytes. -/
theorem TRow.frame (c : Env0 rt S σ0 dim m0) {i : Nat} {d d' : MachineData} (h : TRow rt S σ0 dim m0 σ B P T i d)
    {env : Env} {S' : SState} (hm : Match env S' d') (hwf : env.WFRo) (hmem : env.mem0 = d.dmem)
    (hb : env.regions[0]? = some (frameLo m0, 6648)) (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df)
    (hw : S'.mem.all (fun w => w.r == 0 && decide (w.off + w.n ≤ 448) &&
      (decide (w.off + w.n ≤ 8) || decide (16 ≤ w.off))) = true)
    (hsl : trOffs.all (fun o => decide (o + 8 ≤ 6640) &&
      S'.mem.all (fun w => w.r == 0 && (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true) :
    TRow rt S σ0 dim m0 σ B P T i d' ∧ SameOutside d.dmem d'.dmem (InRange (frameLo m0) 448) := by
  have hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64 := (c.frame_ok h.traj).2
  have hl := c.dim_le
  have hlt := h.lt
  have hs : SameOutside d.dmem d'.dmem (InRange (frameLo m0) 448) := hmem ▸ same_of_writes hm hwf hb (by omega) (by
    refine List.all_eq_true.mpr fun w hw' => ?_
    have := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega)
  have hs' : SameOutside d.dmem d'.dmem (InRange (frameLo m0) 6648) := fun p hp => hs p fun h' => hp (by
    unfold InRange at h' ⊢; omega)
  have hk : Kept d.dmem d'.dmem := hmem ▸ hm.kept_ro hwf
  have hdim : W d'.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim) :=
    W_frame_block hm hwf hb hnw (o := 0) (by omega) (fun w hw' => by
      have := List.all_eq_true.mp hw w hw'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      omega) (by rw [hmem]; simpa using h.hdim)
  refine ⟨{ rsp := hrsp
            traj := traj_write h.traj c.entry hs hk fun p hp => .inl (low_scratch c hp)
            hdim := by simpa using hdim
            pushed := Pushed.keep h.pushed fun o h1 h2 x hx => W_keep hx hs (low_out c (by omega) h2)
            df := hdf.trans h.df
            blkB := h.blkB
            blkP := h.blkP
            blkT := h.blkT
            live := h.live
            sl := Slots.keep_block hm hwf hb hnw (hmem ▸ h.sl) hsl
            sc := h.sc.keep (by omega) fun n hn x hx => h.blkP.keep_frame c hs' (by omega) hx
            tab := fun j hj x hx => h.blkT.keep_frame c hs' (by omega) (h.tab j hj x hx)
            lt := h.lt }, hs⟩

/-- Word `u` of the buffer is in the frame. -/
theorem buf_in_frame (c : Env0 rt S σ0 dim m0) {u : Nat} (hu : u < 768) {p : BitVec 64}
    (hp : InRange (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)) 8 p) : InRange (frameLo m0) 6648 p := by
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have := c.rsp
  have := c.hS
  rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)] at hp
  rw [inRange_iff (by omega)]
  omega

/-- **`TRow` across a block that writes word `u` of the buffer.** -/
theorem TRow.store (c : Env0 rt S σ0 dim m0) {i : Nat} {d d' : MachineData} (h : TRow rt S σ0 dim m0 σ B P T i d)
    {u : Nat} (hu : u < 768) (hs : SameOutside d.dmem d'.dmem (InRange (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)) 8))
    (hk : Kept d.dmem d'.dmem) (hrsp : rspOf d' = fbase m0) (hdf : d'.df = d.df) :
    TRow rt S σ0 dim m0 σ B P T i d' := by
  have hl := c.dim_le
  have hlt := h.lt
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have hr := c.rsp
  have hS := c.hS
  have hs' : SameOutside d.dmem d'.dmem (InRange (frameLo m0) 6648) := fun p hp => hs p fun h' =>
    hp (buf_in_frame c hu h')
  have keep : ∀ o, o + 8 ≤ 440 ∨ 6584 ≤ o → o + 8 ≤ 6640 → ∀ x,
      W d.dmem (fbase m0 + BitVec.ofNat 64 o) x → W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o h1 h2 x hx => W_keep hx hs (frame_apart c h2 (by omega) (by omega) (by omega))
  exact { rsp := hrsp
          traj := traj_write h.traj c.entry hs hk fun p hp => .inl (by
            rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega),
              Sym.toNat_add_ofNat _ _ (by omega)] at hp
            exact scratch_of_sub hr.1 (by omega) (by omega))
          hdim := by simpa using keep 0 (.inl (by omega)) (by omega) _ (by simpa using h.hdim)
          pushed := Pushed.keep h.pushed fun o h1 h2 x hx => keep o (.inr h1) h2 x hx
          df := hdf.trans h.df
          blkB := h.blkB
          blkP := h.blkP
          blkT := h.blkT
          live := h.live
          sl := fun p hp => by
            have ho := (List.of_mem_zip hp).1
            simp only [trOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
            exact keep p.1 (.inl (by omega)) (by omega) _ (h.sl p hp)
          sc := h.sc.keep (by omega) fun n hn x hx => h.blkP.keep_frame c hs' (by omega) hx
          tab := fun j hj x hx => h.blkT.keep_frame c hs' (by omega) (h.tab j hj x hx)
          lt := h.lt }

/-- Frame words below the buffer kept by a block that writes word `u` of the buffer. -/
theorem Slots.keep_buf (c : Env0 rt S σ0 dim m0) {d d' : DataMem} {os : List Nat} {xs : List (BitVec 64)}
    (h : Slots d m0 os xs) {u : Nat} (hu : u < 768)
    (hs : SameOutside d d' (InRange (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)) 8)) (hos : ∀ o ∈ os, o + 8 ≤ 440) :
    Slots d' m0 os xs :=
  h.keep hs fun o ho => frame_apart c (by have := hos o ho; omega) (by omega) (by omega) (.inl (by have := hos o ho; omega))

/-- **The buffer after word `u` is written.** -/
theorem Buf.write (c : Env0 rt S σ0 dim m0) {d d' : DataMem} {i u : Nat} (h : Buf d m0 dim i u) (hu : u < 768)
    (hs : SameOutside d d' (InRange (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)) 8))
    (hw : W d' (fbase m0 + BitVec.ofNat 64 (440 + 8 * u)) ((tW dim i).getD u 0)) : Buf d' m0 dim i (u + 1) := by
  intro v hv
  rcases Nat.lt_or_ge v u with h' | h'
  · exact W_keep (h v h') hs (frame_apart c (by omega) (by omega) (by omega) (by omega))
  · obtain rfl : v = u := by omega
    exact hw

end

end

end ProverAsm.Commit.X64.Standard

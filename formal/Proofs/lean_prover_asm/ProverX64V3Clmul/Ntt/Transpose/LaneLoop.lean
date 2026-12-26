module

public import ProverX64V3Clmul.Ntt.Transpose.LaneFacts
public import ProverX64V3Clmul.Ntt.Transpose.Zero
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the lane loop

The lane loop (`c192`, `PL`) writes the tile in the buffer lane by lane: a padding lane's words
zeros (its first row at `c192`, the next at `c210`, `P210`), a message lane's the message's (`c240`,
`P240`). It ends with the buffer holding the whole tile (`c306`, `P306`).

The values the walks compute are numbers below `2^64` (`ofNat`): `lane_vals` and the rows' counters.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **At the copy out** (`c306`): the tile's facts, the scratch borrowed with the tile in its buffer
(ghost `54`). -/
def P306 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  TS x g d ∧ ∃ l len, RtIn x d l len (2 ^ 64 - 1) ∧ x.c.chunk ≤ 8 * len ∧ g 54 = l.1 ∧
    Filled x (g 54) (g 30).toNat x.c.rowWords d.dmem

/-- **A padding lane's row `r ≥ 1`** (`c210`): the lane loop's facts, the row's word (ghost `56`), the
words left after it (ghost `57`, in bytes), the rows before it done. -/
def P210 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g d ∧ (g 47).toNat < x.c.pad ∧ ∃ r, 1 ≤ r ∧ r < x.c.tileRows ∧
    g 56 = g 54 + BitVec.ofNat 64 (8 * (r * x.c.rowWords + (g 47).toNat)) ∧
    g 57 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - (r * x.c.rowWords + (g 47).toNat))) ∧
    Rows x (g 54) (g 30).toNat (g 47).toNat r d.dmem

/-- **A message lane's row `r`** (`c240`): the lane loop's facts, the row's word in the buffer (ghost
`56`) and in the message (ghost `58`), the words left (ghost `57`) and the rows left (ghost `59`), in
bytes, the rows before it done. -/
def P240 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PL x g d ∧ x.c.pad ≤ (g 47).toNat ∧ ∃ r, r < x.c.tileRows ∧
    g 56 = g 54 + BitVec.ofNat 64 (8 * (r * x.c.rowWords + (g 47).toNat)) ∧
    g 58 = x.c.msg + BitVec.ofNat 64 (8 * msgIdx x (g 30).toNat (g 47).toNat r) ∧
    g 57 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - (r * x.c.rowWords + (g 47).toNat))) ∧
    g 59 = BitVec.ofNat 64 (8 * (x.c.tileRows - 1 - r)) ∧
    Rows x (g 54) (g 30).toNat (g 47).toNat r d.dmem

end

public section

/-! ## Numbers below `2^64` -/

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem toNat_ofNat_lt {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

section
variable [Kraken.Labels]

/-- An `eq` test on numbers. -/
theorem eq_cond {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (u = v) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, ha, hb]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ofNat_inj hu hv]

/-- An `ult` test on numbers. -/
theorem ult_cond {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (SBool.cmp .ult .W64 a b).eval env = decide (u < v) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, ha, hb, BitVec.ult, toNat_ofNat_lt hu, toNat_ofNat_lt hv]

theorem add_eval {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) :
    (Sym.bin .add .W64 a b).eval env = BitVec.ofNat 64 (u + v) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb, BitVec.ofNat_add]

theorem mul_eval {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) :
    (Sym.bin .mul .W64 a b).eval env = BitVec.ofNat 64 (u * v) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb]
  exact ofNat_mul_ofNat u v

theorem sub_eval {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hvu : v ≤ u) :
    (Sym.bin .sub .W64 a b).eval env = BitVec.ofNat 64 (u - v) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_ofNat_lt hu, toNat_ofNat_lt (by omega)]; exact hvu),
    toNat_ofNat_lt hu, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]

theorem lit_eval {env : Env} {n : Nat} : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

/-- `b + ~a`, `a < b`: `b - 1 - a`. -/
theorem addNot_eval {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) (huv : u < v) (hv : v < 2 ^ 64) :
    (Sym.bin .add .W64 b (.un .not .W64 a)).eval env = BitVec.ofNat 64 (v - 1 - u) := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, ha, hb]
  rw [BitVec.add_comm, not_add_ofNat huv hv]
  congr 1
  omega

/-- `-1 + v`, `-8 + v`: `v - 1`, `v - 8`. -/
theorem addNeg_eval {env : Env} {a : Sym} {u c : Nat} (ha : a.eval env = BitVec.ofNat 64 u) (hc : c ≤ u)
    (hu : u < 2 ^ 64) :
    (Sym.bin .add .W64 a (.lit (2 ^ 64 - c))).eval env = BitVec.ofNat 64 (u - c) ∧
      (Sym.bin .add .W64 (.lit (2 ^ 64 - c)) a).eval env = BitVec.ofNat 64 (u - c) := by
  have e : BitVec.ofNat 64 u + BitVec.ofNat 64 (2 ^ 64 - c) = BitVec.ofNat 64 (u - c) := by
    rw [← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show u + (2 ^ 64 - c) = (u - c) + 2 ^ 64 by omega,
      Nat.add_mod_right]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha]
  exact ⟨e, by rw [BitVec.add_comm]; exact e⟩

/-- `v >> 3` of `8 v'`. -/
theorem shr3_eval {env : Env} {a : Sym} {u : Nat} (ha : a.eval env = BitVec.ofNat 64 (8 * u))
    (hu : 8 * u < 2 ^ 64) : (Sym.bin .shr .W64 a (.lit 3)).eval env = BitVec.ofNat 64 u := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 (8 * u)) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hu, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]
  omega

end

section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
/-- A byte of a word region's range is the word's. -/
theorem inLim_word {env : Env} {r : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, 8))
    {a : BitVec 64} (h : InLim env [(r, 0, 8)] a) : ∃ k < 8, a = b + BitVec.ofNat 64 k := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb] at hb'
  cases hb'
  dsimp only at h1 h2
  exact addr_of_range (by omega) (by omega)

/-- The bounds of the lane loop: the lane below `row_words`, at most the chunk, the chunk's bytes,
the message's words. -/
theorem lane_bounds (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hTS : TS x g d) :
    x.c.rowWords ≤ x.c.chunk ∧ 8 * x.c.chunk ≤ 2 ^ 64 ∧ x.c.msgLen < 2 ^ 64 ∧ x.c.rows < 2 ^ 64 ∧
      x.c.pad < 2 ^ 64 ∧ ((g 30).toNat + 1) * x.c.tileRows ≤ x.c.rows ∧
      x.c.msgLen = (x.c.rowWords - x.c.pad) * x.c.rows := by
  have hg := hx.geom
  have hcap := hx.capture
  refine ⟨by rw [hg.2.2.2.1]; exact Nat.le_mul_of_pos_left _ hg.2.1, TS.chunk8 hx hTS,
    hcap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, hg.2.2.2.2.2⟩
  have ht := hx.tiles (Nat.lt_of_le_of_lt hTS.2.2.1 hTS.2.2.2.1)
  have := hTS.2.2.2.1
  unfold TCapture.tiles at ht
  have h1 : (g 30).toNat + 1 ≤ x.c.rows / x.c.tileRows := by omega
  exact (Nat.le_div_iff_mul_le hg.2.1).mp h1

/-- `pad` and `rows` at a cut whose first fourteen regions are `.L…_13`'s. -/
theorem pad_rows_loads [Host] {k : Nat} (hx : Ok x) {c : Cut2} (hc : c.rs.take 14 = rsV)
    {g : Nat → BitVec 64} {d : MachineData} (hVG : VG x g) (hmo : MemOk x d.dmem) :
    (Sym.load 11 0 8).eval (c.envAt k g d) = BitVec.ofNat 64 x.c.pad ∧
      (Sym.load 12 0 8).eval (c.envAt k g d) = BitVec.ofNat 64 x.c.rows := by
  have hmap := hx.capture
  have hr : ∀ r, r < 14 → (c.envAt k g d).regions[r]? = (rsV[r]?).map fun p ↦ (g p.1, p.2) :=
    fun r hr ↦ by
      show (c.regions g)[r]? = _
      rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc]
  have hb11 : (c.envAt k g d).regions[11]? = some (x.c.pPad, 8) := by
    rw [hr 11 (by decide), ← hVG.2.2.1]; rfl
  have hb12 : (c.envAt k g d).regions[12]? = some (x.c.pRows, 8) := by
    rw [hr 12 (by decide), ← hVG.2.2.2.1]; rfl
  exact ⟨load_at hb11 (BitVec.add_zero _) (hmo.word hx pad_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    load_at hb12 (BitVec.add_zero _) (hmo.word hx rows_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

/-- **A write in the lines** keeps the tile's facts and the runtime. -/
theorem lane_mem (hx : Ok x) {d d' : MachineData} {g : Nat → BitVec 64} (hTS : TS x g d)
    {l : BitVec 64 × Nat} {len f : Nat} (hIn : RtIn x d l len f) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → InRange (lineBlock l).1 (lineBlock l).2 a) (hdf : d'.df = d.df) :
    TS x g d' ∧ RtIn x d' l len f := by
  obtain ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf0⟩ := hTS
  obtain ⟨_, _, _, _, hR⟩ := id hIn
  have hfoot : ∀ a, W a → Foot x a := fun a h ↦
    (hR.linesOut hx.tlsT (hW a h)).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  exact ⟨⟨hHG, hVG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hs hfoot, hmo.trans hx hs hfoot,
    hdf.trans hdf0⟩, hIn.frame hx hk hs fun a h ↦ .inr (hW a h)⟩

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **An edge of the lane loop**: its writes in the lines, its cuts' dirty ranges the same. -/
theorem lane_edge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) A P g st (rtRel x.Rel)) {S : SState}
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B p S lim = true) (hcov : A.dirty.all (covered σ [] A B) = true)
    (e30 : gOf σ (A.envAt k g st.data) 30 = g 30)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → x.Out a ∨ Unm x.m0 a)
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 176 x.Out (Hh x) B P' (gOf σ (A.envAt k g st.data)) st' (rtRel x.Rel) := by
  refine hA.next_out hm hpc hok hfr hal hbd (fun a h ↦ ?_) hP
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov h)
    · exact (hlim a h).elim (fun h ↦ .inr (.inr h)) fun h ↦ .inr (.inl (.inr h))
  · unfold Hh at h ⊢
    rw [e30]
    exact .inr (.inl h)

end

section
variable [Kraken.Labels] {x : Ctx}

/-- The lanes before `lane` stay filled under a write of a word of lane `lane`. -/
theorem Filled.keep {b : BitVec 64} {t lane j N : Nat} {d d' : DataMem} (h : Filled x b t lane d)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ a, W a → ∃ k < 8, a = b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k)
    (hj : j % x.c.rowWords = lane) (hjN : j < N) (hcN : x.c.chunk ≤ N) (hnw : b.toNat + 8 * N ≤ 2 ^ 64) :
    Filled x b t lane d' := fun i hi hl ↦
  BytesAt.keepWord (h i hi hl) tileBytes_length hs hW hnw (by omega) hjN fun he ↦ by rw [he] at hl; omega

/-- The rows before `r` of a lane stay under a write of its row `r`. -/
theorem Rows.keep {b : BitVec 64} {t lane r N : Nat} {d d' : DataMem} (h : Rows x b t lane r d)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ a, W a → ∃ k < 8, a = b + BitVec.ofNat 64 (8 * (r * x.c.rowWords + lane)) + BitVec.ofNat 64 k)
    (hN : r * x.c.rowWords + lane < N) (hnw : b.toNat + 8 * N ≤ 2 ^ 64) (hl : lane < x.c.rowWords) :
    Rows x b t lane r d' := fun r' hr' ↦ by
  have hle : r' * x.c.rowWords + x.c.rowWords ≤ r * x.c.rowWords := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr'
  refine BytesAt.keepWord (h r' hr') tileBytes_length hs hW hnw (by omega) hN fun he ↦ ?_
  generalize r' * x.c.rowWords = p at hle he
  generalize r * x.c.rowWords = q at hle he
  omega

/-- A lane's row `r` written: its rows before `r + 1`. -/
theorem Rows.succ {b : BitVec 64} {t lane r : Nat} {d : DataMem} (h : Rows x b t lane r d)
    (hw : BytesAt d (b + BitVec.ofNat 64 (8 * (r * x.c.rowWords + lane)))
      (x.c.tileBytes x.m0.dmem t (r * x.c.rowWords + lane))) : Rows x b t lane (r + 1) d := by
  intro r' hr'
  rcases Nat.lt_or_ge r' r with h' | h'
  · exact h r' h'
  · obtain rfl : r' = r := by omega
    exact hw

omit [Kraken.Labels] in
/-- A message lane's word: below the message's length. -/
theorem msgIdx_lt {t lane r : Nat} (hp : x.c.pad ≤ lane) (hl : lane < x.c.rowWords)
    (ht : (t + 1) * x.c.tileRows ≤ x.c.rows) (hm : x.c.msgLen = (x.c.rowWords - x.c.pad) * x.c.rows) :
    msgIdx x t lane r + x.c.tileRows - r ≤ x.c.msgLen := by
  unfold msgIdx
  have h1 : (x.c.rowWords - 1 - lane + 1) * x.c.rows ≤ (x.c.rowWords - x.c.pad) * x.c.rows :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  rw [Nat.succ_mul] at ht
  rw [hm]
  generalize (x.c.rowWords - 1 - lane) * x.c.rows = A at *
  generalize (x.c.rowWords - x.c.pad) * x.c.rows = B at *
  generalize t * x.c.tileRows = C at *
  omega

end

end

end ProverX64V3Clmul.Ntt.Transpose

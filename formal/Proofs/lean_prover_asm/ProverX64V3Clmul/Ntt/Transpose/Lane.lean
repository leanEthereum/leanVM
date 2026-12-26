module

public import ProverX64V3Clmul.Ntt.Transpose.Borrow
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the lane loop's entry

From `.L…_13` (`c98`) with lines enough for the tile (`8 · len ≥` the tile's length), the closure
takes the borrow (the flag `-1`) and enters the lane loop (`c192`) at lane `0`: `c98_c192`.

At the lane loop's head (`PL`): the tile's facts (`TS`), `tile_rows` and `row_words` (ghosts `36`,
`37`), the lane `l` (ghost `47`) below `row_words`, its pointers and counters, the scratch borrowed
with its buffer at ghost `54`, and the tile's words of the lanes before `l` in the buffer (`Filled`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one)
open ProverAsm.Witness.X64.Tramp (Mapped.append)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **A tile's facts** from `.L…_13` to its end: the regions' and values' ghosts, the tile `t` (ghost
`30`) in `[lo, hi)`, the tiles before it done, the bytes the closure only reads as at the entry, the
direction flag clear. -/
def TS [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HG x g ∧ VG x g ∧ (reg x.m0 .rsi).toNat ≤ (g 30).toNat ∧ (g 30).toNat < (reg x.m0 .rdx).toNat ∧
    Done x (g 30).toNat d.dmem ∧ MemOk x d.dmem ∧ d.df = false

/-- The buffer at `b` holds tile `t`'s words of the lanes below `lane`. -/
def Filled [Kraken.Labels] (x : Ctx) (b : BitVec 64) (t lane : Nat) (d : DataMem) : Prop :=
  ∀ i < x.c.chunk, i % x.c.rowWords < lane →
    BytesAt d (b + BitVec.ofNat 64 (8 * i)) (x.c.tileBytes x.m0.dmem t i)

/-- The values `.L…_13` reads into the lane loop's ghosts. -/
def σ192 : List (Nat × Sym) :=
  [(55, .load 8 16 8), (47, .lit 0), (48, .load 8 16 8), (49, v49S), (52, v52S), (53, v53S),
    (37, .load 10 0 8), (36, .load 9 0 8), (54, .load 8 16 8)]

/-- **At the lane loop's head** (`c192`). -/
def PL [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  TS x g d ∧ g 36 = BitVec.ofNat 64 x.c.tileRows ∧ g 37 = BitVec.ofNat 64 x.c.rowWords ∧
    (g 47).toNat < x.c.rowWords ∧ g 55 = g 54 + BitVec.ofNat 64 (8 * (g 47).toNat) ∧ g 48 = g 55 ∧
    g 52 = g 55 + BitVec.ofNat 64 (8 * x.c.rowWords) ∧
    g 49 = BitVec.ofNat 64 (8 * x.c.chunk - 8 - 8 * (g 47).toNat) ∧
    g 53 = g 49 - BitVec.ofNat 64 (8 * x.c.rowWords) ∧
    ∃ l len, RtIn x d l len (2 ^ 64 - 1) ∧ x.c.chunk ≤ 8 * len ∧ g 54 = l.1 ∧
      Filled x (g 54) (g 30).toNat (g 47).toNat d.dmem

end

public section

theorem ofNat_mul_ofNat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod, Nat.mod_mod]

/-- `-8 + 8 c` is `8 c - 8` for `c ≥ 1`. -/
theorem m8_add {c : Nat} (hc : 1 ≤ c) :
    BitVec.ofNat 64 m8 + BitVec.ofNat 64 (c * 8) = BitVec.ofNat 64 (8 * c - 8) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show m8 + c * 8 = (8 * c - 8) + 2 ^ 64 by unfold m8; omega, Nat.add_mod_right]

/-- An unsigned comparison of values below `2^64`. -/
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A byte of a scratch's cell from its base, as a range of the cell's region `8`. -/
theorem cell_lim_off {env : Env} {c : BitVec 64} (hb8 : env.regions[8]? = some (c, 40))
    (hnw : NoWrap c scratchCellBytes) {o e i : Nat} (hi : i < 40)
    (h : InLim env [(8, o, e)] (c + BitVec.ofNat 64 i)) : o ≤ i ∧ i < e := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb8] at hb
  cases hb
  unfold NoWrap scratchCellBytes at hnw
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  dsimp only at h1 h2
  omega

/-- A byte of a pair of ranges is a byte of one. -/
theorem inLim_pair {env : Env} {q1 q2 : Nat × Nat × Nat} {a : BitVec 64}
    (h : InLim env [q1, q2] a) : InLim env [q1] a ∨ InLim env [q2] a := by
  obtain ⟨q, hq, rest⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl ⟨q, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q, List.mem_singleton_self _, rest⟩

/-- **The borrow flag set**: a scratch whose cell from byte `8` is kept, its flag now `f'`. -/
theorem ScratchF.setFlag {d d' : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat} {f f' len : Nat}
    (h : ScratchF d c l f len) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hr : ∀ i, 8 ≤ i → i < scratchCellBytes → ¬ R (c + BitVec.ofNat 64 i))
    (hf : WordAt d' c 8 f') : ScratchF d' c l f' len := by
  obtain ⟨-, h8, h16, ⟨h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ o n, 8 ≤ o → o + n ≤ scratchCellBytes → ∀ i < n,
      (d.get? (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
        ¬ R (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n ho hon i hi _ ↦ by
    rw [add_ofNat_add]; exact hr _ (by omega) (by omega)
  exact ⟨hf, h8.of_sameOutside hs (off 8 8 (le_refl _) (by decide)),
    h16.of_sameOutside hs (off 16 8 (by decide) (by decide)),
    ⟨h24.of_sameOutside hs (off 24 8 (by decide) (by decide)), hlen⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide) (by decide)), hs32⟩, hal, hnw,
    fun i hi ↦ hk _ (hmap i hi), fun i hi ↦ hk _ (hcm i hi), hcnw⟩

/-- The flag `-1` written whole. -/
theorem wordAt_m1 {d : DataMem} {c : BitVec 64}
    (h : BytesAt d (c + BitVec.ofNat 64 0) ((List.range 8).map (Sym.byteOf (BitVec.ofNat 64 m1)))) :
    WordAt d c 8 (2 ^ 64 - 1) := by
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have h' := h i (by simpa using hi)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h'
  rw [h']
  simp only [List.getElem_map, List.getElem_range]
  interval_cases i <;> rfl

variable [Kraken.Labels] {x : Ctx}

/-- **`.L…_13`'s regions are none of the runtime's memory at the entry** (`RtMem`): a byte of the
first fourteen regions of a cut whose regions those are was data memory, not the runtime's and in
no scratch's lines. -/
theorem regV_off (hx : Ok x) {c : Cut2} (hc : c.rs.take 14 = rsV) {g : Nat → BitVec 64}
    (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb) (e5 : g 5 = x.a)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {r : Nat}
    (hr : r < 14) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ ∀ i < n, ¬ RtMem x.σ0 x.T x.lines x.m0.dmem (b + BitVec.ofNat 64 i) := by
  have h0 := hx.tlsT
  have hmap := hx.capture
  have ro : ∀ {q : BitVec 64 × Nat}, q ∈ tlmRegions x.c x.a → Mapped x.m0.dmem q.1 q.2 →
      0 < q.2 → 0 < q.2 ∧ ∀ i < q.2, ¬ RtMem x.σ0 x.T x.lines x.m0.dmem (q.1 + BitVec.ofNat 64 i) :=
    fun hq hm hn ↦ ⟨hn, fun i hi hp ↦ by
      have hc := hx.regions _ hq _ (inRange_self hi)
      rcases hp with h | h | ⟨j, hj, h⟩
      · exact hc.2.1 h
      · have := hm i hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact hc.2.2.2 j hj (.inr h)⟩
  have got : ∀ {l : Label}, l ∈ runtimeSyms → 0 < 8 ∧
      ∀ i < 8, ¬ RtMem x.σ0 x.T x.lines x.m0.dmem (gotAddr l + BitVec.ofNat 64 i) := fun hl ↦
    ⟨by decide, fun i hi hp ↦ by
      have hg := hx.got.1 _ hl
      rcases hp with h | h | ⟨j, hj, h⟩
      · exact hg.2.2 i hi h
      · have := hg.1.1 i hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · have hpos : 0 < (x.lines j).2 := by
          rcases Nat.eq_zero_or_pos (x.lines j).2 with h' | h'
          · unfold InRange lineBlock at h; simp only [h', Nat.mul_zero] at h; omega
          · exact h'
        exact hx.got.2.1 _ ((hx.tls j hj).2.1 hpos) _ hl i hi h⟩
  obtain ⟨h20, h21, h22, h23, h29, -⟩ := hHG
  obtain ⟨e24, e25, e26, e27, e28, -⟩ := hVG
  rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc] at hb
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals simp only [rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e17]
    refine ⟨by decide, fun i hi hp ↦ ?_⟩
    have hs := (hx.frameByte hi).2.1
    rcases hp with h | h | ⟨j, hj, h⟩
    · exact hx.stackNotOwn hs h
    · have := hx.stackMapped hs
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hx.scratchOff j hj _ (.inr h) hs
  · obtain ⟨rfl, rfl⟩ := hb; rw [e5]; exact ro a_mem (mapped8 hmap.1) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb; rw [e18]; exact got memcpy_mem
  · obtain ⟨rfl, rfl⟩ := hb; rw [e19]; exact got memset_mem
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h20]
    exact ro (List.mem_of_mem_tail cl_mem) (Mapped.append (mapped8 hmap.2.1) (mapped8 hmap.2.2.1))
      (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h21]
    exact ro (List.mem_of_mem_tail fp_mem) (mapped8 hmap.2.2.2.1) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h22]
    exact ro (List.mem_of_mem_tail view_mem) (Mapped.append (Mapped.append (mapped8 hmap.2.2.2.2.1)
      (mapped8 hmap.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.1)) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h23]
    exact ro (List.mem_of_mem_tail cap_mem) (Mapped.append (Mapped.append (Mapped.append
      (Mapped.append (Mapped.append (Mapped.append (mapped8 hmap.2.2.2.2.2.2.2.1)
      (mapped8 hmap.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.1))
      (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.1))
      (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h29]
    refine ⟨by decide, fun i hi hp ↦ ?_⟩
    have hts := hx.tls 0 h0
    have hin : InRange x.cell scratchCellBytes (x.cell + BitVec.ofNat 64 i) := inRange_self hi
    rcases hp with h | h | ⟨j, hj, h⟩
    · exact (hts.2.2.2.1 _ hin).1 h
    · have := mapped_of_inRange hts.1.2.2.2.2.2.2.2.2.1 hin
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · by_cases hj0 : j = 0
      · subst hj0; exact (hts.2.2.2.1 _ hin).2 h
      · exact hts.2.2.1 j hj (Ne.symm hj0) _ (.inl hin) (.inr h)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e24]
    exact ro (List.mem_of_mem_tail tr_mem) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e25]
    exact ro (List.mem_of_mem_tail rw_mem) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e26]
    exact ro (List.mem_of_mem_tail pad_mem) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e27]
    exact ro (List.mem_of_mem_tail rows_mem) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (Nat.zero_lt_succ _)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [e28]
    refine ro (List.mem_of_mem_tail st_mem) (fun i hi ↦ ?_) (Nat.zero_lt_succ _)
    obtain rfl : i = 0 := by omega
    rw [show x.c.pStream + BitVec.ofNat 64 0 = x.c.pStream from BitVec.add_zero _,
      hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rfl
  · omega

/-- **The lines are apart from `.L…_13`'s regions**: a byte of the lines of worker `0`'s scratch
is in none of the first fourteen regions of a cut whose regions those are. -/
theorem linesNotV (hx : Ok x) {c : Cut2} (hc : c.rs.take 14 = rsV) {g : Nat → BitVec 64}
    (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb) (e5 : g 5 = x.a)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {σ : RtState}
    {l : BitVec 64 × Nat} (hF : RtFacts x σ l) {r : Nat} (hr : r < 14) {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) :
    0 < n ∧ ∀ i < n, ¬ InRange (lineBlock l).1 (lineBlock l).2 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hn, hoff⟩ := regV_off hx hc hHG hVG e17 e5 e18 e19 hr hb
  exact ⟨hn, fun i hi hp ↦ hoff i hi (hF.2.1 0 hx.tlsT _ (by rw [lines0_zero]; exact hp))⟩

end

public section
variable [Host] {k : Nat} {x : Ctx}

/-- The scratch's words at a cut whose region `8` is the cell. -/
theorem cell_loads {c : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hb8 : (c.envAt k g d).regions[8]? = some (x.cell, 40)) {l : BitVec 64 × Nat} {f len : Nat}
    (h : ScratchF d.dmem x.cell l f len) :
    (Sym.load 8 24 8).eval (c.envAt k g d) = BitVec.ofNat 64 len ∧
      (Sym.load 8 16 8).eval (c.envAt k g d) = l.1 ∧
      (Sym.load 8 8 8).eval (c.envAt k g d) = BitVec.ofNat 64 l.2 := by
  have ld : ∀ o, (Sym.load 8 o 8).eval (c.envAt k g d) =
      BitVec.ofNat 64 (wordOf d.dmem (x.cell + BitVec.ofNat 64 o) 8) := fun o ↦ by
    show (c.envAt k g d).load 8 o 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb8]
    rfl
  refine ⟨by rw [ld, show x.cell + BitVec.ofNat 64 24 = x.cell + 24#64 from rfl, h.2.2.2.1.1.2],
    by rw [ld, show x.cell + BitVec.ofNat 64 16 = x.cell + 16#64 from rfl, h.2.2.1.2,
      BitVec.ofNat_toNat, BitVec.setWidth_eq],
    by rw [ld, show x.cell + BitVec.ofNat 64 8 = x.cell + 8#64 from rfl, h.2.1.2]⟩

/-- `row_words` and `tile_rows` at a cut whose first fourteen regions are `.L…_13`'s. -/
theorem val_loads (hx : Ok x) {c : Cut2} (hc : c.rs.take 14 = rsV) {g : Nat → BitVec 64}
    {d : MachineData} (hVG : VG x g) (hmo : MemOk x d.dmem) :
    (Sym.load 9 0 8).eval (c.envAt k g d) = BitVec.ofNat 64 x.c.tileRows ∧
      (Sym.load 10 0 8).eval (c.envAt k g d) = BitVec.ofNat 64 x.c.rowWords := by
  have hmap := hx.capture
  have hr : ∀ r, r < 14 → (c.envAt k g d).regions[r]? = (rsV[r]?).map fun p ↦ (g p.1, p.2) :=
    fun r hr ↦ by
      show (c.regions g)[r]? = _
      rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc]
  have hb9 : (c.envAt k g d).regions[9]? = some (x.c.pTileRows, 8) := by
    rw [hr 9 (by decide), ← hVG.1]; rfl
  have hb10 : (c.envAt k g d).regions[10]? = some (x.c.pRowWords, 8) := by
    rw [hr 10 (by decide), ← hVG.2.1]; rfl
  exact ⟨load_at hb9 (BitVec.add_zero _) (hmo.word hx tr_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
    load_at hb10 (BitVec.add_zero _) (hmo.word hx rw_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩

/-- **The lane loop's entry** at lane `0`, from a cut `A` whose regions from `.L…_13` hold: the
new region `14` (the lane's word of the buffer) and the aliases, given `PL`, the edge and its cover
(the lines it writes are outer memory or the heap part's). -/
theorem enter192 (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) A P g st (rtRel x.Rel))
    {S : SState} {lim : List (Nat × Nat × Nat)} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 192))
    (hok : edgeOk2 σ192 A c192 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ Hh x g a →
      InLim (c192.envAt k (gOf σ192 (A.envAt k g st.data)) st'.data) c192.dirty a ∨
        Hh x (gOf σ192 (A.envAt k g st.data)) a ∨ x.Out a)
    (e17 : gOf σ192 (A.envAt k g st.data) 17 = x.fb) (e5 : gOf σ192 (A.envAt k g st.data) 5 = x.a)
    (e18 : gOf σ192 (A.envAt k g st.data) 18 = gotAddr "memcpy")
    (e19 : gOf σ192 (A.envAt k g st.data) 19 = gotAddr "memset")
    (e47 : gOf σ192 (A.envAt k g st.data) 47 = 0#64)
    (hP : PL x (gOf σ192 (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel) := by
  refine ⟨gOf σ192 (A.envAt k g st.data), ?_⟩
  obtain ⟨⟨hHG', hVG', -, -, -, hmo', -⟩, -, -, -, e55', -, -, -, -, l, len, hIn, hle, e54, -⟩ := id hP
  have h0 := hx.tlsT
  have e55 : (gOf σ192 (A.envAt k g st.data)) 55 = l.1 := by rw [e55', e47, e54]; simp
  have hcpos := hx.chunk_pos
  obtain ⟨_, -, hF1, -, hF1'⟩ := hIn
  have hl1 : 1 ≤ l.2 := by have := hF1.2.2.2.1.2; omega
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF1.2.2.2.2.2.2.1
  have hmapL : Mapped st'.data.dmem l.1 (lineBytes * l.2) := hF1.2.2.2.2.2.2.2.1
  refine hA.next_out (S := S) (B := c192) (σ := σ192) (p := 14) (lim := lim) hm hpc hok ?_ ?_
    (fun q hq ↦ by simp [c192, base] at hq) hcov hP
  · intro r hr b n hb
    obtain ⟨q, hq, rfl, rfl⟩ := regions_some hb
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r
    iterate 9 exact absurd hr (by decide)
    rcases r with _ | _ | _ | _ | _ | _ | r
    iterate 5 exact absurd hr (by decide)
    · simp [c192, base, rsV, rsH, rs0] at hq
      subst hq
      dsimp only
      rw [show (gOf σ192 (A.envAt k g st.data)) 55 = l.1 from e55]
      have hlb : ∀ i < 8, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 i) :=
        fun i hi ↦ inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)
      refine ⟨fun i hi ↦ hmapL i (by unfold lineBytes; omega), by unfold NoWrap; omega,
        fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd (by decide) h, fun _ i hi ↦ ?_⟩
      · obtain ⟨q2, hq2, -, -⟩ := regions_some hb2
        have hr2 : r2 < 14 := by
          rcases Nat.lt_or_ge r2 15 with h | h
          · omega
          · rw [List.getElem?_eq_none (by simp [c192, base, rsV, rsH, rs0]; omega)] at hq2
            cases hq2
        obtain ⟨hn2, hnot⟩ := linesNotV hx (c := c192) rfl hHG' hVG' e17 e5 e18 e19 hF1' hr2 hb2
        exact apart_of_ne (by decide) hn2 fun i hi j hj e ↦ hnot j hj (e ▸ hlb i hi)
      · exact (hF1'.linesOut h0 (hlb i hi)).imp id Option.isNone_iff_eq_none.mp
    · simp [c192, base, rsV, rsH, rs0] at hq
  · intro q hq
    rw [show c192.aliases = aliasesV ++ [lwAlias] from rfl, List.mem_append] at hq
    rcases hq with hq | hq
    · exact aliasesV_eval (c := c192) hx rfl hHG' hVG' hmo' q hq
    · rw [List.mem_singleton] at hq
      subst hq
      have hb14 : (c192.envAt k (gOf σ192 (A.envAt k g st.data)) st'.data).regions[14]? = some ((gOf σ192 (A.envAt k g st.data)) 55, 8) := rfl
      show (gOf σ192 (A.envAt k g st.data)) 54 + (gOf σ192 (A.envAt k g st.data)) 47 * BitVec.ofNat 64 8 = (c192.envAt k (gOf σ192 (A.envAt k g st.data)) st'.data).base 14 + BitVec.ofInt 64 0
      rw [Env.base_eq hb14, e47, e54, show (gOf σ192 (A.envAt k g st.data)) 55 = l.1 from e55, BitVec.zero_mul, BitVec.add_zero,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The borrow taken** at `.L…_13`: a walk from `c98` that writes the frame from `lo` to `hi` and
the borrow flag, `-1`, keeps the runtime with the scratch borrowed; its writes are a step's bytes. -/
theorem c98_borrow (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel)) {S : SState} {lo hi : Nat} (hhi : hi ≤ 176)
    {st' : MachineState} (hm : Match (c98.envAt k g st.data) S st'.data)
    (hwi : writesWithin S [(0, lo, hi), (8, 0, 8)] = true)
    (hfl : (List.range 8).all (fun i ↦ findWrite 8 i S.mem == some (.lit m1, i)) = true)
    {l : BitVec 64 × Nat} {len : Nat} (hIn : RtIn x st.data l len 0) :
    RtIn x st'.data l len (2 ^ 64 - 1) ∧
      ∀ a, InLim (c98.envAt k g st.data) [(0, lo, hi), (8, 0, 8)] a → Foot x a := by
  have hHG := hA.p.1.1
  let env := c98.envAt k g st.data
  have h0 := hx.tlsT
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨_, _, hF0, _⟩ := id hIn
  have hcnw : NoWrap x.cell scratchCellBytes := hF0.2.2.2.2.2.2.2.2.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hWf : ∀ a, InLim env [(0, lo, hi), (8, 0, 8)] a →
      scratchRet x.m0 x.n a ∨ InRange x.cell scratchCellBytes a := fun a h ↦
    (inLim_pair h).imp (fun h ↦ (hx.frameLim (c := c98) rfl (g17_eq hA) hhi h).1)
      (fun h ↦ cell_lim hb8 (by decide) h)
  have hflag : WordAt st'.data.dmem x.cell 8 (2 ^ 64 - 1) := by
    refine wordAt_m1 (hm.bytesAt_write hb8 (o := 0) (n := 8) (v := .lit m1) (by decide) fun i hi ↦ ?_)
    rw [Nat.zero_add]
    exact beq_iff_eq.mp (List.all_eq_true.mp hfl i (List.mem_range.mpr hi))
  have hF1 : ScratchF st'.data.dmem x.cell l (2 ^ 64 - 1) len :=
    hF0.setFlag hk hW (fun i h8 hi hR ↦ by
      rcases inLim_pair hR with h | h
      · exact (hx.linesOff _ (.inl (inRange_self hi))).1
          (hx.frameLim (c := c98) rfl (g17_eq hA) hhi h).1
      · have := cell_lim_off hb8 hcnw hi h
        omega) hflag
  exact ⟨RtIn.frame' hx hIn hk hW (fun p hp ↦ (hWf p hp).elim .inl (.inr ∘ .inr)) hF1,
    fun a h ↦ (hWf a h).elim .inl fun h ↦ .inr (.inr (.inr ⟨0, h0, .inl h⟩))⟩

/-- **To the lane loop** at lane `0` by the edge `σ192`, from a cut `A` whose first fourteen regions
are `.L…_13`'s: given the tile's facts after the edge, the scratch borrowed with lines `l` and a
length enough for the tile, the cell's buffer word `l.1`. -/
theorem to192 (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) A P g st (rtRel x.Rel)) (hc : A.rs.take 14 = rsV)
    (hVG : VG x g) (hmo : MemOk x st.data.dmem) (e18 : g 18 = gotAddr "memcpy")
    (e19 : g 19 = gotAddr "memset") {S : SState} {lim : List (Nat × Nat × Nat)} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 192))
    (hok : edgeOk2 σ192 A c192 14 S lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ Hh x g a →
      InLim (c192.envAt k (gOf σ192 (A.envAt k g st.data)) st'.data) c192.dirty a ∨
        Hh x (gOf σ192 (A.envAt k g st.data)) a ∨ x.Out a)
    (hTS : TS x g st'.data) {l : BitVec 64 × Nat} {len : Nat} (hIn : RtIn x st'.data l len (2 ^ 64 - 1))
    (hle : x.c.chunk ≤ 8 * len) (hptr : (Sym.load 8 16 8).eval (A.envAt k g st.data) = l.1) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel) := by
  let env := A.envAt k g st.data
  let g' := gOf σ192 env
  obtain ⟨htr, hrw⟩ := val_loads (c := A) hx hc hVG hmo
  have hrw' : env.load 10 0 8 = BitVec.ofNat 64 x.c.rowWords := hrw
  have h43 : env.vars 43 = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have e55 : g' 55 = l.1 := hptr
  have e54 : g' 54 = l.1 := hptr
  have e47 : g' 47 = 0#64 := rfl
  have hP : PL x g' st'.data := by
    refine ⟨hTS, htr, hrw, by rw [e47]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hx.geom.1, ?_, rfl, ?_,
      ?_, ?_, l, len, hIn, hle, e54, fun i _ h ↦ absurd h (by rw [e47]; exact Nat.not_lt_zero _)⟩
    · rw [e55, e54, e47]; exact (BitVec.add_zero _).symm
    · show v52S.eval env = (Sym.load 8 16 8).eval env + _
      simp only [v52S, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hrw', ofNat_mul_ofNat, Nat.mul_comm]
    · show v49S.eval env = _
      simp only [v49S, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [h43, ofNat_mul_ofNat, e47, show (0#64).toNat = 0 from rfl, Nat.mul_zero, Nat.sub_zero]
      exact m8_add hx.chunk_pos
    · show v53S.eval env = v49S.eval env - _
      simp only [v53S, v49S, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hrw', ofNat_mul_ofNat, Nat.mul_comm]
  exact enter192 hx hA hm hpc hok hcov (g17_eq hA : g 17 = x.fb) (hA.fixed.regs .rdi : g 5 = _) e18 e19 e47 hP

/-- **`.L…_13` to the lane loop**, with lines enough for the tile: the borrow taken. -/
theorem c98_c192 (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel)) {st' : MachineState}
    (hm : Match (c98.envAt k g st.data) w98.S3 st'.data)
    (hc : ((SBool.cmp .ult .W64 (.bin .mul .W64 (.load 8 24 8) (.lit 8)) (.var 43)).not).eval
      (c98.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + 192)) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel) := by
  obtain ⟨⟨hHG, hlo, hhi, hdone, hmo, hrt, hdf⟩, hVG⟩ := hA.p
  obtain ⟨l, len, hIn0⟩ := (rtNow_iff hx).mp hrt
  obtain ⟨_, _, hF0, _⟩ := id hIn0
  let env := c98.envAt k g st.data
  let g' := gOf σ192 env
  have hok := w98_3
  have hwi : writesWithin w98.S3 [(0, 16, 128), (8, 0, 8)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨hlen, hptr, -⟩ := cell_loads hb8 hF0
  have hlen' : env.load 8 24 8 = BitVec.ofNat 64 len := hlen
  have h43 : env.vars 43 = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have hclt := hx.chunk_lt
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF0.2.2.2.2.2.2.1
  have hlenl : len ≤ l.2 := hF0.2.2.2.1.2
  -- The lines hold the tile.
  have hle : x.c.chunk ≤ 8 * len := by
    have h := hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at h
    rw [hlen', h43, ofNat_mul_ofNat, ult_ofNat (show len * 8 < 2 ^ 64 by omega) hclt] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  -- The writes: the frame and the borrow flag.
  obtain ⟨hIn, hfoot⟩ := c98_borrow hx hA (by decide) hm hwi w98_3_flag hIn0
  have e30 : g' 30 = g 30 := rfl
  exact to192 hx hA rfl hVG hmo
    ((Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl))
    ((Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)) hm hpc hok
    (fun a h ↦ (covered_cov (ex := []) (fun _ _ ↦ rfl) w98_3_cov (H' := Hh x g')
      (fun a h ↦ by unfold Hh at h ⊢; rwa [e30]) a h).imp_right .inl)
    ⟨hHG, hVG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hW hfoot, hmo.trans hx hW hfoot, hm.df.trans hdf⟩
    hIn hle hptr

end

end ProverX64V3Clmul.Ntt.Transpose

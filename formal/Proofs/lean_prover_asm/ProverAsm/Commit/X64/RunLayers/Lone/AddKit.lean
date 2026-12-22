module

public import ProverAsm.Commit.X64.RunLayers.Lone.C45

/-!
# The lone-layer closure: what the loops' steps share

- `Rows.xor_step`: the add loop's step, the bottom row's words `c … c + m - 1` of row pair `j`
  xored with the top row's, is `c + m` lanes done when the twiddle is zero;
- `wordOf_byteOf`, `K.ofLane_xor`: a word written byte by byte, and `K`'s sum as the xor of lanes;
- `R13_apart`, `fresh_pair`: a loop's two new regions, chunks of the block's top and bottom rows,
  born (the block is outer memory from `c22` on);
- `P265`, `P294`, `P311`: the add loop's cuts (sixteen, four and one lane at a time).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## Words -/

/-- A word whose eight bytes are a value's. -/
theorem wordOf_byteOf {d : DataMem} {p v : BitVec 64}
    (h : ∀ t < 8, d.get? (p + BitVec.ofNat 64 t) = some (byteOf v t)) : wordOf d p 8 = v.toNat := by
  have hb : (List.range 8).map (fun i => (d.get? (p + BitVec.ofNat 64 i)).getD 0) =
      (List.range 8).map fun i => byteOf v (0 + i) :=
    List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi), Nat.zero_add]; rfl
  have he := ofBytes_byteOf v 0 8
  rw [← hb, ofBytes_natCast, ofBytes_range, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt v.isLt] at he
  exact Int.ofNat_inj.mp he

/-- `K`'s sum, as the code computes it: the xor of the lanes. -/
theorem kAt_xor {x y : BitVec 64} :
    K.ofLane (UInt64.ofNat (x ^^^ y).toNat) = K.ofLane (UInt64.ofNat x.toNat) +
      K.ofLane (UInt64.ofNat y.toNat) := by
  apply K.ext
  simp [K.toBitVec_add]

/-! ## A leaf's xor of two chunks -/

theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply, low, ext]

/-- Word `t` of the add loop's leaves: the bottom chunk's (region `14`) xor the top chunk's
(`13`). -/
def xorS (t : Nat) : Sym := .bin .xor .W64 (.load 14 (8 * t) 8) (.load 13 (8 * t) 8)

/-- `K`'s sum of two words of memory, as the code computes it. -/
theorem kAt_ofNat_xor (x y : Nat) :
    K.ofLane (UInt64.ofNat (BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 y).toNat) =
      K.ofLane (UInt64.ofNat x) + K.ofLane (UInt64.ofNat y) := by
  apply K.ext
  rw [K.toBitVec_add, K.toBitVec_ofLane, K.toBitVec_ofLane, K.toBitVec_ofLane,
    UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat', BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- **A leaf that xors `m` words of the top chunk into the bottom chunk's**: word `t` of the bottom
chunk after it is the sum of the two words before. -/
theorem xor_leaf [Kraken.Labels] {env : Env} {Sy : SState} {d' : MachineData}
    (hm : Match env Sy d') {m : Nat} {b13 b14 : BitVec 64} {n13 n14 : Nat}
    (h13 : env.regions[13]? = some (b13, n13)) (h14 : env.regions[14]? = some (b14, n14))
    (hn : 8 * m ≤ n14) (hw : ∀ t < m, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (xorS t, u))
    {t : Nat} (ht : t < m) :
    kAt d'.dmem (b14 + BitVec.ofNat 64 (8 * t)) =
      kAt env.mem0 (b14 + BitVec.ofNat 64 (8 * t)) + kAt env.mem0 (b13 + BitVec.ofNat 64 (8 * t)) := by
  have hby := hm.bytesAt_write h14 (o := 8 * t) (n := 8) (by omega) (hw t ht)
  have hword : wordOf d'.dmem (b14 + BitVec.ofNat 64 (8 * t)) 8 = ((xorS t).eval env).toNat :=
    wordOf_byteOf fun u hu => by
      have := hby u (by simp; omega)
      simp only [List.getElem_map, List.getElem_range] at this
      exact this
  have e14 : env.base 14 = b14 := Env.base_eq h14
  have e13 : env.base 13 = b13 := Env.base_eq h13
  unfold kAt
  rw [hword]
  show K.ofLane (UInt64.ofNat (BinOp.apply .xor .W64 (env.load 14 (8 * t) 8)
    (env.load 13 (8 * t) 8)).toNat) = _
  rw [xor64, load_eq, load_eq, e14, e13, kAt_ofNat_xor]

/-! ## The add loop's step on the block -/

/-- **The add loop's step**: with the twiddle zero, xoring words `c … c + m - 1` of row pair `j`'s
bottom row with its top row's, the rest of the block as it was, is `c + m` lanes done. -/
theorem Rows.xor_step {a : LoneArgs} {d0 d d' : DataMem} {j c m : Nat} (h : Rows a d0 d j c)
    (htw : a.tw = 0) (hj : j < a.half)
    (hbot : ∀ l, c ≤ l → l < c + m →
      blkAt a d' (a.half + j) l = blkAt a d (a.half + j) l + blkAt a d j l)
    (hrest : ∀ r < 2 * a.half, ∀ l < a.n, ¬(r = a.half + j ∧ c ≤ l ∧ l < c + m) →
      blkAt a d' r l = blkAt a d r l) :
    Rows a d0 d' j (c + m) := by
  intro r hr l hl
  have hb : (bfly a.tw (inAt a d0 r l) (inAt a d0 (a.half + r) l)).1 = inAt a d0 r l := by
    rw [bfly_fst, htw, zero_mul, add_zero]
  have hb2 : (bfly a.tw (inAt a d0 r l) (inAt a d0 (a.half + r) l)).2 =
      inAt a d0 r l + inAt a d0 (a.half + r) l := by
    rw [bfly_snd, htw, zero_mul, add_zero]
  have htop : blkAt a d' r l = blkAt a d r l := hrest r (by omega) l hl (by omega)
  by_cases hin : r = j ∧ c ≤ l ∧ l < c + m
  · obtain ⟨rfl, h1, h2⟩ := hin
    have hnd : ¬Done r c r l := by unfold Done; omega
    obtain ⟨hu, hv⟩ := (h r hr l hl).2 hnd
    refine ⟨fun _ => ⟨by rw [htop, hu, hb], by rw [hbot l h1 h2, hu, hv, hb2]; exact add_comm _ _⟩,
      fun hd => absurd (.inr ⟨rfl, h2⟩) hd⟩
  · have hbt : blkAt a d' (a.half + r) l = blkAt a d (a.half + r) l :=
      hrest (a.half + r) (by omega) l hl fun ⟨h1, h2⟩ => hin ⟨by omega, h2⟩
    have hd : Done j (c + m) r l ↔ Done j c r l := by
      unfold Done
      constructor
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact .inl h1
        · exact .inr ⟨rfl, by omega⟩
    rw [htop, hbt, hd]
    exact h r hr l hl

/-- The test of the add loop's tail, `n & 12` (the low byte): `n mod 16 < 4`. -/
theorem and12_8 : ∀ x : BitVec 8, (x &&& 12#8 == 0#8) = decide (x.toNat % 16 < 4) := by decide

theorem eq_and12 (n : Nat) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n)
    (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = decide (n % 16 < 4) := by
  have h := and12_8 (BitVec.ofNat 8 n)
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)] at h
  rw [← h]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-- An add loop's chunks from lane `c` of row pair `j`: the top row's at ghost `72`, the bottom
row's at `73`. -/
theorem chunk_at {a : LoneArgs} {g : Nat → BitVec 64} {j c : Nat} (hadd : AddG a g)
    (hrow : AddRow a g j) (h72 : g 72 = g 38 + BitVec.ofNat 64 (8 * c)) (h73 : g 73 = g 72 + g 39) :
    g 72 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)) ∧
      g 73 = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)) := by
  have e72 : g 72 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)) := by
    rw [h72, hrow.2.1, addr_add, Nat.mul_add]
  refine ⟨e72, ?_⟩
  rw [h73, e72, hadd.2.2.1, addr_add]
  congr 2
  rw [Nat.add_mul, Nat.mul_comm a.half a.n]
  ring

/-- A word of row `r` is before or after `m` words from lane `c` of row `q`, when not among them. -/
theorem word_apart {n r l q c m : Nat} (hl : l < n) (hcm : c + m ≤ n)
    (h : ¬(r = q ∧ c ≤ l ∧ l < c + m)) : r * n + l < q * n + c ∨ q * n + c + m ≤ r * n + l := by
  rcases Nat.lt_trichotomy r q with hr | rfl | hr
  · have := Nat.mul_le_mul_right n (show r + 1 ≤ q by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right n (show q + 1 ≤ r by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

/-- **The add loop's step on a chunk**: a leaf that xors `m` words of row pair `j`'s top row from
lane `c` (region `13`) into its bottom row's (region `14`), writing nothing else, is `c + m` lanes
done. -/
theorem Rows.chunk [Kraken.Labels] {a : LoneArgs} {d0 : DataMem} {env : Env} {Sy : SState}
    {d' : MachineData} (hm : Match env Sy d') (hwf : env.WFRo) {j c m n13 n14 : Nat}
    (h : Rows a d0 env.mem0 j c) (htw : a.tw = 0) (hj : j < a.half) (hcm : c + m ≤ a.n)
    (hnw : a.blk.toNat + 8 * a.be ≤ 2 ^ 64) (hbe : a.be = 2 * (a.n * a.half))
    (h13 : env.regions[13]? = some (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)), n13))
    (h14 : env.regions[14]? = some (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)), n14))
    (hn14 : 8 * m ≤ n14) (hw : ∀ t < m, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (xorS t, u))
    (hlim : writesWithin Sy [(14, 0, 8 * m)] = true) : Rows a d0 d'.dmem j (c + m) := by
  have hrow := Nat.mul_le_mul_right a.n (show a.half + j + 1 ≤ 2 * a.half by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hrow
  refine Rows.xor_step h htw hj (fun l h1 h2 => ?_) (fun r hr l hl hn => ?_)
  · have e14 : a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + l)) =
        a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)) + BitVec.ofNat 64 (8 * (l - c)) := by
      rw [addr_add]; congr 2; omega
    have e13 : a.blk + BitVec.ofNat 64 (8 * (j * a.n + l)) =
        a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)) + BitVec.ofNat 64 (8 * (l - c)) := by
      rw [addr_add]; congr 2; omega
    unfold blkAt
    rw [e14, e13, xor_leaf hm h13 h14 hn14 hw (by omega)]
  · have hx := word_apart (q := a.half + j) hl hcm hn
    have hrl := Nat.mul_le_mul_right a.n (show r + 1 ≤ 2 * a.half by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm a.half a.n] at hrl
    unfold blkAt kAt
    congr 2
    refine wordOf_congr fun i hi => hm.sameOutside_within hwf hlim _ ?_
    rintro ⟨q, hq, b, sz, hb, hlo, hhi⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [h14] at hb
    cases hb
    dsimp only at hlo hhi
    have hm0 : 0 < m := by omega
    have eb : (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c))).toNat =
        a.blk.toNat + 8 * ((a.half + j) * a.n + c) := toNat_add_ofNat _ _ (by omega)
    have ex1 : (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l))).toNat =
        a.blk.toNat + 8 * (r * a.n + l) := toNat_add_ofNat _ _ (by omega)
    have ex : (a.blk + BitVec.ofNat 64 (8 * (r * a.n + l)) + BitVec.ofNat 64 i).toNat =
        a.blk.toNat + 8 * (r * a.n + l) + i := by
      rw [toNat_add_ofNat _ _ (by omega), ex1]
    rw [eb, ex] at hlo hhi
    omega

/-! ## The loops' regions: chunks of the block -/

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- **`R13`'s regions are apart from the block's bytes.** -/
theorem R13_apart (h : LonePre S a m0) (hS : 400 ≤ S) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (R13 a m0)[r]? = some (b, n)) {x : BitVec 64} {w : Nat} (h1 : a.blk.toNat ≤ x.toNat)
    (h2 : x.toNat + w ≤ a.blk.toNat + 8 * a.be) : Apart x w b n ∧ Apart b n x w := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hg := frame_geom 296 (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  unfold Apart
  rcases R13_cases hr with hx | hx | hx
  · obtain ⟨-, -, -, hap⟩ := offs_ok h _ hx
    unfold Apart at hap
    dsimp only at hap
    omega
  · cases hx
    rw [h48]
    omega
  · cases hx
    omega

/-- A chunk of the block: data memory where the entry's is kept, not wrapping, outer memory. -/
theorem chunk_facts (h : LonePre S a m0) {d : MachineData} (hk : Kept m0.dmem d.dmem) {x : BitVec 64}
    {w : Nat} (h1 : a.blk.toNat ≤ x.toNat) (h2 : x.toNat + w ≤ a.blk.toNat + 8 * a.be) :
    Mapped d.dmem x w ∧ NoWrap x w ∧ ∀ i < w, OutB S a m0 (x + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, hbm, -⟩ := pre_parts h
  have hnw := blk_nw h
  have hx : ∀ i < w, x + BitVec.ofNat 64 i = a.blk + BitVec.ofNat 64 (x.toNat - a.blk.toNat + i) :=
    fun i hi => BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun i hi => .inr ?_⟩
  · rw [hx i hi]
    exact hk _ (hbm _ (by omega))
  · rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

/-- **A loop's two new regions** (`13` and `14`), born chunks of the block, the second past the
first. -/
theorem fresh_pair (h : LonePre S a m0) (hS : 400 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) {t u : BitVec 64} {w : Nat}
    (hR : B.regions g' = R13 a m0 ++ [(t, w), (u, w)]) (hborn : B.born = [13, 14])
    (ht1 : a.blk.toNat ≤ t.toNat) (ht2 : t.toNat + w ≤ u.toNat)
    (hu : u.toNat + w ≤ a.blk.toNat + 8 * a.be) : Fresh2 m0 d (OutB S a m0) B g' 13 := by
  have ht := chunk_facts (S := S) (w := w) h hk ht1 (by omega)
  have hu' := chunk_facts (S := S) (w := w) h hk (by omega) hu
  have hR13 : ∀ r2, r2 < 13 → (B.regions g')[r2]? = (R13 a m0)[r2]? := fun r2 hr2 => by
    rw [hR, List.getElem?_append_left (by simp [R13, R10]; omega)]
  intro r hr b n hb
  rw [hR] at hb
  have hlt : r < 15 := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp [R13, R10]; omega)] at hb
    cases hb
  obtain rfl | rfl : r = 13 ∨ r = 14 := by omega
  · simp [R13, R10] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨ht.1, ht.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd (by rw [hborn]; simp) hn,
      fun _ i hi => .inl (ht.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · rw [hR13 r2 hr2] at hb2
      exact (R13_apart h hS hb2 ht1 (by omega)).1
    · rw [hR] at hb2
      have : r2 = 14 := by
        by_contra hne'
        rw [List.getElem?_eq_none (by simp [R13, R10]; omega)] at hb2
        cases hb2
      subst this
      simp [R13, R10] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      omega
  · simp [R13, R10] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨hu'.1, hu'.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd (by rw [hborn]; simp) hn,
      fun _ i hi => .inl (hu'.2.2 i hi)⟩
    by_cases hr2 : r2 < 13
    · rw [hR13 r2 hr2] at hb2
      exact (R13_apart h hS hb2 (by omega) hu).1
    · rw [hR] at hb2
      have : r2 = 13 := by
        by_contra hne'
        rw [List.getElem?_eq_none (by simp [R13, R10]; omega)] at hb2
        cases hb2
      subst this
      simp [R13, R10] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      omega

end

/-! ## A leaf into a loop's cut -/

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

omit [Host] in
/-- The ghosts below `m`, kept by an edge that sets only ghosts from `m` on. -/
theorem gOf_below [Kraken.Labels] {E : Env} {m j : Nat} (hj : j < m) :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, m ≤ q.1) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_below (E := E) hj (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (by omega)]
    exact ih

/-- The regions of a cut whose templates are `rs13`'s and two more: `R13` and the two. -/
theorem R_two {B : Cut} {p q w : Nat} (hB : B.rs = rs13 ++ [(p, w), (q, w)])
    {g : Nat → BitVec 64} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48) (h5 : g 5 = a.env)
    (hG : G11 a m0 g) : B.regions g = R13 a m0 ++ [(g p, w), (g q, w)] := by
  have := rs13_R (B := { B with rs := rs13 }) rfl h17 h5 hG
  show B.rs.map (fun p => (g p.1, p.2)) = _
  rw [hB, List.map_append, ← this]
  rfl

/-- **A leaf into a loop's cut** `B` (`R13`'s regions, then the cut's own) from a cut whose first
regions are `R13`'s (as `G11` says): the leaf writes the block or the frames; `B`'s new regions, aliases and facts
given `LoneBase` after the leaf. -/
theorem to_cut (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2} {X : List (Nat × Nat)}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs13 ++ X) (hBbd : B.bounds = bnds)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : LoneBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      (∀ r < 13, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = (R13 a m0)[r]?) →
      Fresh2 m0 st'.data (OutB S a m0) B (gOf σ (A.envAt k g st.data)) 13 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hb' := base_step hb rfl rfl hA.wf hm hw hlim
  have hG' := G11_of hG hlow
  have h17 : gOf σ (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 48 :=
    (hlow 17 (by omega)).trans hA.fixed.base_eq
  have h5 : gOf σ (A.envAt k g st.data) 5 = a.env :=
    (hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)
  have hR' : ∀ r < 13, (B.regions (gOf σ (A.envAt k g st.data)))[r]? = (R13 a m0)[r]? := by
    intro r hr
    have := rs13_R (B := { B.toCut with rs := rs13 }) rfl h17 h5 hG'
    rw [Cut.regions_get, hBrs, List.getElem?_append_left (by simp [rs13, rs11]; omega), ← this,
      Cut.regions_get]
  obtain ⟨hfr, hal, hq⟩ := hQ hb' hG' hR'
  have hbase : ∀ r < 13, ((B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r) =
      (((R13 a m0)[r]?).map (·.1)).getD 0 := fun r hr => by
    show (((B.regions _)[r]?).map (·.1)).getD 0 = _
    rw [hR' r hr]
  exact ⟨_, hA.nextF hm hpc hok hfr hal
    (by rw [hBbd]; exact bnds_ok h hS ((hbase 4 (by omega)).trans rfl) ((hbase 3 (by omega)).trans rfl))
    (fun x hx => hx.elim (fun hx => (hcov x hx).imp id id) .inr) hq⟩

/-- **A leaf into an add loop's cut** `B` (`R13`'s regions, then the chunks of `w` bytes of the top
and the bottom row at ghosts `p` and `q`, born): the chunks' places and aliases and `B`'s facts
given. -/
theorem to_loop (h : LonePre S a m0) (hS : 400 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    {p q w : Nat} (hBrs : B.rs = rs13 ++ [(p, w), (q, w)]) (hborn : B.born = [13, 14])
    (hBbd : B.bounds = bnds) {s13 s14 : Sym} {o13 o14 : Int}
    (hBal : B.aliases = cellAl ++ [(s13, 13, o13), (s14, 14, o14)])
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (ht1 : a.blk.toNat ≤ (gOf σ (A.envAt k g st.data) p).toNat)
    (ht2 : (gOf σ (A.envAt k g st.data) p).toNat + w ≤ (gOf σ (A.envAt k g st.data) q).toNat)
    (hu : (gOf σ (A.envAt k g st.data) q).toNat + w ≤ a.blk.toNat + 8 * a.be)
    (hs13 : s13.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      gOf σ (A.envAt k g st.data) p + BitVec.ofInt 64 o13)
    (hs14 : s14.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      gOf σ (A.envAt k g st.data) q + BitVec.ofInt 64 o14)
    (hQ : LoneBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' := by
  refine to_cut h hS hA hb hG hm hpc hok hlim hcov hBrs hBbd hlow
    fun hb' hG' hR' => ?_
  have hRB := R_two (B := B.toCut) hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
  refine ⟨fresh_pair h hS (hA.kept.trans (hm.kept_ro hA.wf)) hRB hborn ht1 ht2 hu, fun q hq => ?_,
    hQ hb' hG'⟩
  rw [hBal] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact cellAl_ok h hR' hb' q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hs13]
      show _ = ((B.regions _)[13]?.map (·.1)).getD 0 + _
      rw [hRB]
      rfl
    · rw [hs14]
      show _ = ((B.regions _)[14]?.map (·.1)).getD 0 + _
      rw [hRB]
      rfl

/-- **A leaf into the add loop's row head** `c239` from a loop cut: `c239`'s facts given. -/
theorem to_c239 (h : LonePre S a m0) (hS : 400 ≤ S) {A : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : LoneBase S a m0 st.data)
    (hG : G11 a m0 g) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + c239.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A c239 13 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (c239.envAt k (gOf σ (A.envAt k g st.data)) st'.data) c239.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : LoneBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) c239 Q g' st' :=
  to_cut h hS hA hb hG hm hpc hok hlim hcov (X := []) rfl rfl hlow fun hb' hG' hR' =>
    ⟨fresh2_none (by decide), cellAl_ok h hR' hb', hQ hb' hG'⟩

omit [Host] in
/-- The writes of a leaf in region `14`, a chunk of the block, are in the block. -/
theorem inBlk14 [Kraken.Labels] {E : Env} {b : BitVec 64} {n W : Nat}
    (h14 : E.regions[14]? = some (b, n)) (h1 : a.blk.toNat ≤ b.toNat)
    (h2 : b.toNat + W ≤ a.blk.toNat + 8 * a.be) (hnw : a.blk.toNat + 8 * a.be ≤ 2 ^ 64)
    {l : List (Nat × Nat × Nat)} (hl : l.all (fun q => q.1 == 14 && decide (q.2.2 ≤ W)) = true) :
    ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := by
  rintro x ⟨q, hq, b', sz, hb, hlo, hhi⟩
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, h14] at hb
  cases hb
  rw [inRange_iff hnw]
  omega

/-- **An add loop's chunks of `m` words from lane `c` of row pair `j`**, in numbers: the top row's
`t` and the bottom row's `u`, apart, within the block. -/
theorem place (h : LonePre S a m0) {j c m : Nat} (hj : j < a.half) (hcm : c + m ≤ a.n) (hm : 0 < m)
    {t u : BitVec 64} (ht : t = a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)))
    (hu : u = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c))) :
    t.toNat = a.blk.toNat + 8 * (j * a.n + c) ∧ u.toNat = a.blk.toNat + 8 * ((a.half + j) * a.n + c) ∧
      a.blk.toNat ≤ t.toNat ∧ t.toNat + 8 * m ≤ u.toNat ∧ u.toNat + 8 * m ≤ a.blk.toNat + 8 * a.be := by
  have hbe := (nums a h).1
  have hnw := blk_nw h
  have hjn := Nat.mul_le_mul_right a.n (show j + 1 ≤ a.half by omega)
  rw [Nat.add_mul, Nat.one_mul] at hjn
  have hnh : a.n ≤ a.half * a.n := Nat.le_mul_of_pos_left _ (by omega)
  have e : (a.half + j) * a.n = a.half * a.n + j * a.n := Nat.add_mul _ _ _
  rw [Nat.mul_comm a.n a.half] at hbe
  have et : t.toNat = a.blk.toNat + 8 * (j * a.n + c) := by rw [ht]; exact toNat_add_ofNat _ _ (by omega)
  have eu : u.toNat = a.blk.toNat + 8 * ((a.half + j) * a.n + c) := by
    rw [hu]; exact toNat_add_ofNat _ _ (by omega)
  refine ⟨et, eu, ?_, ?_, ?_⟩ <;> omega

omit [Host] in
/-- Two words equal as numbers below `2 ^ 64`. -/
theorem ofNat_beq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun he => hxy (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this)
    simp [hxy, hne]

omit [Host] in
/-- The writes of a leaf that checks into a cut. -/
theorem writes_of_edgeOkF {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Host] in
/-- The writes of a `ret` leaf. -/
theorem writes_of_exitOk {fsz : Nat} {A : Cut} {Sy : SState} {x : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A Sy x lim = true) : writesWithin Sy lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

omit [Host] in
/-- A count down by `d` (the code adds `2 ^ 64 - d`). -/
theorem add_neg_ofNat {x d : Nat} (hd : d ≤ x) (hx : x < 2 ^ 64) (hd' : d < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - d) + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - d) := by
  rw [← ofNat_sub hd hx, BitVec.add_comm, BitVec.sub_eq_add_neg]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd']

omit [Host] in
/-- The test of a row's end, `j + 1 = half`. -/
theorem lastRow [Kraken.Labels] {g : Nat → BitVec 64} {j : Nat} (hadd : AddG a g) (hrow : AddRow a g j)
    (hj : j < a.half) (hhw : a.half < 2 ^ 64) {b : Bool}
    (hb : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1)) (g 32) = b) :
    j + 1 = a.half ↔ b = true := by
  rw [eq64, add64, hrow.1, hadd.2.1, ← BitVec.ofNat_add, ofNat_beq (by omega) hhw] at hb
  subst hb
  simp

/-- The ghosts at the next row's head: the row's index (`30`) and its rows (`37`, `38`) a row
on. -/
def σNext : List (Nat × Sym) := [(30, .bin .add .W64 (.var 30) (.lit 1)),
  (37, .bin .add .W64 (.var 46) (.var 37)), (38, .bin .add .W64 (.var 46) (.var 38))]

/-- Row pair `j + 1` at the next row's head. -/
theorem next30 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    (h30 : g 30 = BitVec.ofNat 64 j) : gOf σNext (A.envAt k g d) 30 = BitVec.ofNat 64 (j + 1) := by
  show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _
  rw [add64, h30, ← BitVec.ofNat_add]

/-- **The next row's head** after row pair `j`'s last lane, from an add loop's cut `A`. -/
theorem next_row {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData}
    {j : Nat} (hb : LoneBase S a m0 d') (hG : G11 a m0 (gOf σNext (A.envAt k g d))) (hadd : AddG a g)
    (htw : a.tw = 0) (hn : 0 < a.n) (hrow : AddRow a g j) (hj : j + 1 < a.half)
    (hr : Rows a m0.dmem d'.dmem j a.n) : P239 S a m0 (gOf σNext (A.envAt k g d)) d' := by
  have g38' : gOf σNext (A.envAt k g d) 38 = a.blk + BitVec.ofNat 64 (8 * ((j + 1) * a.n)) := by
    show BinOp.apply .add .W64 (g 46) (g 38) = _
    rw [add64, hadd.2.2.2.2.2.2.2, hrow.2.1, BitVec.add_comm, addr_add]
    congr 2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨⟨hb, hG⟩, hadd, htw, hn, j + 1, hj, ⟨?_, g38', ?_⟩, hr.next⟩
  · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _
    rw [add64, hrow.1, ← BitVec.ofNat_add]
  · show BinOp.apply .add .W64 (g 46) (g 37) = BinOp.apply .add .W64 (g 46) (g 38) + _
    rw [add64, add64, hrow.2.2]
    ac_rfl

/-- The bytes an add loop's leaf may touch, from a loop cut whose dirty ranges are the frames'
`fr` (`covered` at `B`) and region `14`'s (in the block, as the leaf's writes). -/
theorem cov_loop {A B : Cut2} {σ : List (Nat × Sym)} {g : Nat → BitVec 64} {st st' : MachineState}
    {fr l lim : List (Nat × Nat × Nat)} (hd : A.dirty = fr ++ l)
    (hc : fr.all (covered σ [] A B) = true)
    (hl : ∀ x, InLim (A.envAt k g st.data) (l ++ lim) x → InRange a.blk (8 * a.be) x) :
    ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x := by
  intro x hx
  rw [hd, List.append_assoc, inLim_append] at hx
  rcases hx with hx | hx
  · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hc hx)
  · exact .inr (hl x hx)

end

/-! ## The add loop's cuts -/

section
variable [Host]

/-- **Sixteen lanes on the add path** (`c265`): row pair `j`, its first `c` lanes done, `c` a multiple
of 16 short of `n` rounded down to 16 (in ghost `71`, what remains); the chunks of sixteen words from
lane `c` of the top row (`72`, RSI 96 bytes on: `70`) and of the bottom row (`73`). -/
def P265 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ AddG a g ∧ a.tw = 0 ∧ ∃ j < a.half, ∃ c, AddRow a g j ∧ c % 16 = 0 ∧
    c + 16 ≤ 16 * (a.n / 16) ∧ g 72 = g 38 + BitVec.ofNat 64 (8 * c) ∧ g 70 = g 72 + 96#64 ∧
    g 71 = BitVec.ofNat 64 (16 * (a.n / 16) - c) ∧ g 73 = g 72 + g 39 ∧ Rows a m0.dmem d.dmem j c

/-- **Four lanes on the add path** (`c294`): row pair `j`, its first `c` lanes done, `c` a multiple of
4 from `n` rounded down to 16 (ghost `76`, the top row there; `74`, the lanes since; `75`, the lanes
of the four-lane part) short of `n` rounded down to 4; the chunks of four words from lane `c`. -/
def P294 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ AddG a g ∧ a.tw = 0 ∧ ∃ j < a.half, ∃ c, AddRow a g j ∧ c % 4 = 0 ∧
    16 * (a.n / 16) ≤ c ∧ c + 4 ≤ 4 * (a.n / 4) ∧ g 74 = BitVec.ofNat 64 (c - 16 * (a.n / 16)) ∧
    g 75 = BitVec.ofNat 64 (4 * (a.n / 4) - 16 * (a.n / 16)) ∧
    g 76 = g 38 + BitVec.ofNat 64 (8 * (16 * (a.n / 16))) ∧ g 77 = g 76 + g 39 ∧
    g 72 = g 38 + BitVec.ofNat 64 (8 * c) ∧ g 73 = g 72 + g 39 ∧ Rows a m0.dmem d.dmem j c

/-- **One lane on the add path** (`c311`): row pair `j`, its first `c` lanes done, `c` from `n`
rounded down to 4 (ghost `78`, the top row there; `81`, the lanes since; `80`, `n mod 4`) short of
`n`; the words of lane `c`. -/
def P311 (S : Nat) (a : LoneArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ AddG a g ∧ a.tw = 0 ∧ ∃ j < a.half, ∃ c, AddRow a g j ∧ 4 * (a.n / 4) ≤ c ∧
    c < a.n ∧ g 81 = BitVec.ofNat 64 (c - 4 * (a.n / 4)) ∧ g 80 = BitVec.ofNat 64 (a.n - 4 * (a.n / 4)) ∧
    g 78 = g 38 + BitVec.ofNat 64 (8 * (4 * (a.n / 4))) ∧ g 79 = g 78 + g 39 ∧
    g 72 = g 38 + BitVec.ofNat 64 (8 * c) ∧ g 73 = g 72 + g 39 ∧ Rows a m0.dmem d.dmem j c

end

end

end ProverAsm.Commit.X64.RunLayers.Lone

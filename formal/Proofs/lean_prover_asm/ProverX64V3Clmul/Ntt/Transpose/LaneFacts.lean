module

public import ProverX64V3Clmul.Ntt.Transpose.Lines

/-!
# `transpose_lane_major`'s task closure: the lane loop's words

The lane loop writes the tile in the buffer at `b` word by word, `b + 8 i` for word `i` (`row_words`
words a row). `Rows`: the rows below `r` of a lane done. `BytesAt.keepWord`: a word stays under a
write of another word (`word_ne`). The words of a padding lane are zeros (`pad_word`); a message
lane's are the message's words as at the entry (`msg_word`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

@[expose] public section

/-- The rows below `r` of lane `lane` of tile `t` in the buffer at `b`. -/
def Rows [Kraken.Labels] (x : Ctx) (b : BitVec 64) (t lane r : Nat) (d : DataMem) : Prop :=
  ∀ r' < r, BytesAt d (b + BitVec.ofNat 64 (8 * (r' * x.c.rowWords + lane)))
    (x.c.tileBytes x.m0.dmem t (r' * x.c.rowWords + lane))

/-- The message's word of lane `lane`, row `r` of tile `t`. -/
def msgIdx (x : Ctx) (t lane r : Nat) : Nat :=
  (x.c.rowWords - 1 - lane) * x.c.rows + t * x.c.tileRows + r

end

public section

/-- Two words' bytes of a block that does not wrap are different. -/
theorem word_ne {b : BitVec 64} {N i j k k' : Nat} (hnw : b.toNat + 8 * N ≤ 2 ^ 64) (hi : i < N)
    (hj : j < N) (hk : k < 8) (hk' : k' < 8)
    (he : b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k') :
    i = j := by
  rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add] at he
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- **A word under a write of another**: the bytes of word `i` stay when memory changes only in word
`j ≠ i`. -/
theorem BytesAt.keepWord {d d' : DataMem} {b : BitVec 64} {N i j : Nat} {bs : List UInt8}
    (h : BytesAt d (b + BitVec.ofNat 64 (8 * i)) bs) (hl : bs.length = 8) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ a, W a → ∃ k < 8, a = b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k)
    (hnw : b.toNat + 8 * N ≤ 2 ^ 64) (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    BytesAt d' (b + BitVec.ofNat 64 (8 * i)) bs := fun k hk ↦ by
  rw [hs _ fun hw ↦ ?_]
  · exact h k hk
  · obtain ⟨k', hk', he⟩ := hW _ hw
    exact hne (word_ne hnw hi hj (by omega) hk' he)

/-- A padding word's bytes. -/
theorem zeros_eq : (List.range 8).map (Sym.byteOf (BitVec.ofNat 64 0)) = List.replicate 8 (0 : UInt8) := by
  decide

/-- A byte of a word read whole. -/
theorem byteOf_ofNat {v i : Nat} (hi : i < 8) :
    Sym.byteOf (BitVec.ofNat 64 v) i = UInt8.ofNat (v / 256 ^ i) := by
  unfold Sym.byteOf
  rw [BitVec.toNat_ofNat]
  have h2 : (2 : Nat) ^ 64 = 2 ^ (8 * i) * 2 ^ (64 - 8 * i) := by rw [← Nat.pow_add]; congr 1; omega
  have h256 : (256 : Nat) ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
  rw [h256, h2, Nat.mod_mul_right_div_self]
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have hd : (2 : Nat) ^ 8 ∣ 2 ^ (64 - 8 * i) := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd _ hd

section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
/-- Word `i` of a tile: its row and its lane. -/
theorem idx_split {rw i : Nat} : i = i / rw * rw + i % rw := (Nat.div_add_mod' i rw).symm

/-- **Lane `lane` complete**: its rows below `tile_rows` done and the lanes before it, all lanes up to
it. -/
theorem Filled.succ {b : BitVec 64} {t lane : Nat} {d : DataMem} (h : Filled x b t lane d)
    (hr : Rows x b t lane x.c.tileRows d) (hg : x.c.Geometry) : Filled x b t (lane + 1) d := by
  intro i hi hl
  rcases Nat.lt_or_ge (i % x.c.rowWords) lane with h' | h'
  · exact h i hi h'
  · have hle : i % x.c.rowWords = lane := by omega
    have hrw : 0 < x.c.rowWords := by have := hg.1; omega
    have hrow : i / x.c.rowWords < x.c.tileRows := by
      rw [hg.2.2.2.1] at hi
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have := hr _ hrow
    rwa [← hle, ← idx_split] at this

omit [Kraken.Labels] in
/-- The rows of a lane in a block of `chunk` words. -/
theorem row_lt {r lane : Nat} (hg : x.c.Geometry) (hr : r < x.c.tileRows) (hl : lane < x.c.rowWords) :
    r * x.c.rowWords + lane < x.c.chunk := by
  rw [hg.2.2.2.1]
  have := Nat.mul_le_mul_right x.c.rowWords (show r + 1 ≤ x.c.tileRows by omega)
  rw [Nat.succ_mul] at this
  omega

omit [Kraken.Labels] in
theorem lane_mod {rw r lane : Nat} (hl : lane < rw) : (r * rw + lane) % rw = lane := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

omit [Kraken.Labels] in
theorem lane_div {rw r lane : Nat} (hl : lane < rw) : (r * rw + lane) / rw = r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]

omit [Kraken.Labels] in
/-- **A padding lane's word**: zeros. -/
theorem pad_word {t r lane : Nat} (hl : lane < x.c.pad) (hrw : lane < x.c.rowWords) :
    x.c.tileBytes x.m0.dmem t (r * x.c.rowWords + lane) = List.replicate 8 0 := by
  unfold TCapture.tileBytes TCapture.srcIdx
  simp only [lane_mod hrw, hl, ↓reduceIte]

omit [Kraken.Labels] in
/-- **A message lane's word**: the message's word `msgIdx`. -/
theorem msg_word {t r lane : Nat} (hl : x.c.pad ≤ lane) (hrw : lane < x.c.rowWords) :
    x.c.tileBytes x.m0.dmem t (r * x.c.rowWords + lane) =
      bytesOf x.m0.dmem (x.c.msg + BitVec.ofNat 64 (8 * msgIdx x t lane r)) 8 := by
  unfold TCapture.tileBytes TCapture.srcIdx msgIdx
  simp only [lane_mod hrw, Nat.not_lt.mpr hl, ↓reduceIte, lane_div hrw]

omit [Kraken.Labels] in
/-- A word of the scratch's lines: data memory, not wrapping, its bytes the lines'. -/
theorem lineWord {d : DataMem} {l : BitVec 64 × Nat} {f len : Nat} (hF : ScratchF d x.cell l f len)
    {j : Nat} (hj : j < 8 * l.2) :
    Mapped d (l.1 + BitVec.ofNat 64 (8 * j)) 8 ∧ NoWrap (l.1 + BitVec.ofNat 64 (8 * j)) 8 ∧
      ∀ k < 8, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k) := by
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [ProverAsm.Runtime.add_ofNat_add]; exact hF.2.2.2.2.2.2.2.1 _ (by unfold lineBytes; omega)
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)

/-- A word of the message: data memory, not wrapping, none of the runtime's memory at the entry, not
outer memory. -/
theorem msgWord (hx : Ok x) {d : DataMem} (hkd : KeptRel (rtRel x.Rel) x.m0.dmem d) {m : Nat} (hm : m < x.c.msgLen) :
    Mapped d (x.c.msg + BitVec.ofNat 64 (8 * m)) 8 ∧ NoWrap (x.c.msg + BitVec.ofNat 64 (8 * m)) 8 ∧
      ∀ k < 8, ¬ RtMem x.σ0 x.T x.lines x.m0.dmem (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 k) ∧
        ¬ x.Out (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 k) ∧
        ¬ scratchRet x.m0 x.n (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 k) ∧
        ¬ InScratch x.cell (x.lines 0) (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 k) := by
  have hmem : (x.c.msg, 8 * x.c.msgLen) ∈ tlmRegions x.c x.a := by simp [tlmRegions]
  have hnw := hx.noWrapR _ hmem
  unfold NoWrap at hnw
  have hmap : Mapped x.m0.dmem x.c.msg (8 * x.c.msgLen) := hx.2.2.2.2.2.2.2.2.2.1
  have hin : ∀ k < 8, InRange x.c.msg (8 * x.c.msgLen) (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 k) :=
    fun k hk ↦ by rw [ProverAsm.Runtime.add_ofNat_add]; exact inRange_self (by omega)
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · have hc := hx.regions _ hmem _ (hin k hk)
    refine hkd.getRt (not_rel hc.2.1 (hc.2.2.2 0 hx.tlsT)) ?_
    rw [ProverAsm.Runtime.add_ofNat_add]; exact hmap _ (by omega)
  · unfold NoWrap; dsimp only at hnw; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · have hc := hx.regions _ hmem _ (hin k hk)
    have hmp := mapped_of_inRange hmap (hin k hk)
    refine ⟨fun h ↦ ?_, not_out hc.1 hc.2.1 (hc.2.2.2 0 hx.tlsT), hc.1, hc.2.2.2 0 hx.tlsT⟩
    rcases h with h | h | ⟨i, hi, h⟩
    · exact hc.2.1 h
    · rw [Option.isNone_iff_eq_none.mp h] at hmp; cases hmp
    · exact hc.2.2.2 i hi (.inr h)

/-- What a region from `14` on is in the lane loop: a word `j` of the buffer (born), or a word `m` of
the message (read-only). -/
@[expose] def LaneRegion (x : Ctx) (B : Cut2) (l : BitVec 64 × Nat) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (r ∈ B.born ∧ n = 8 ∧ ∃ j < 8 * l.2, b = l.1 + BitVec.ofNat 64 (8 * j)) ∨
    (r ∉ B.born ∧ r ∈ B.ro ∧ n = 8 ∧ ∃ m < x.c.msgLen, b = x.c.msg + BitVec.ofNat 64 (8 * m))

end

section
variable [Kraken.Labels] {x : Ctx}

/-- **The lane loop's new regions**: words of the buffer, pairwise different, and words of the
message. -/
theorem fresh_lane (hx : Ok x) {B : Cut2} (hc : B.rs.take 14 = rsV) {g : Nat → BitVec 64}
    (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb) (e5 : g 5 = x.a)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {d : MachineData}
    (hk : KeptRel (rtRel x.Rel) x.m0.dmem d.dmem) {l : BitVec 64 × Nat} {len f : Nat} (hIn : RtIn x d l len f) {p : Nat}
    (hp : 14 ≤ p) (hroV : ∀ r ∈ roV, r ∈ B.ro) (hreg : ∀ r, 14 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → LaneRegion x B l r b n)
    (hdist : ∀ r r2 b b2, r ≠ r2 → 14 ≤ r → 14 ≤ r2 → (B.regions g)[r]? = some (b, 8) →
      (B.regions g)[r2]? = some (b2, 8) → r ∈ B.born → r2 ∈ B.born → b ≠ b2) :
    Fresh2 x.m0 d x.Out B g p := by
  obtain ⟨_, -, hF, -, hR⟩ := id hIn
  have h0 := hx.tlsT
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have lineRt : ∀ {q}, InRange (lineBlock l).1 (lineBlock l).2 q → RtMem x.σ0 x.T x.lines x.m0.dmem q :=
    fun h ↦ hR.2.1 0 h0 _ (by rw [lines0_zero]; exact h)
  -- The bytes of a region from `14` on and of one below.
  have low : ∀ r2 b2 n2, r2 < 14 → (B.regions g)[r2]? = some (b2, n2) →
      0 < n2 ∧ ∀ i < n2, ¬ RtMem x.σ0 x.T x.lines x.m0.dmem (b2 + BitVec.ofNat 64 i) :=
    fun r2 b2 n2 h h2 ↦ regV_off hx hc hHG hVG e17 e5 e18 e19 h h2
  intro r hr b n hb
  have hr14 : 14 ≤ r := Nat.le_trans hp hr
  rcases hreg r hr14 b n hb with ⟨hborn, rfl, j, hj, rfl⟩ | ⟨hborn, hro, rfl, m, hm, rfl⟩
  · obtain ⟨hmap, hnw, hin⟩ := lineWord hF hj
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd hborn h,
      fun _ k hk ↦ (hR.linesOut h0 (hin k hk)).imp id Option.isNone_iff_eq_none.mp⟩
    rcases Nat.lt_or_ge r2 14 with h2 | h2
    · obtain ⟨hn2, hoff⟩ := low r2 b2 n2 h2 hb2
      exact apart_of_ne (by decide) hn2 fun i hi k hk e ↦ hoff k hk (e ▸ lineRt (hin i hi))
    · rcases hreg r2 h2 b2 n2 hb2 with ⟨hborn2, rfl, j2, hj2, rfl⟩ | ⟨-, -, rfl, m2, hm2, rfl⟩
      · have hne' := hdist r r2 _ _ (Ne.symm hne) hr14 h2 hb hb2 hborn hborn2
        have hjj : j ≠ j2 := fun h ↦ hne' (by rw [h])
        exact apart_of_ne (by decide) (by decide) fun i hi k hk e ↦
          hjj (word_ne (N := 8 * l.2) (by omega) hj hj2 hi hk e)
      · obtain ⟨-, -, hm2'⟩ := msgWord hx hk hm2
        exact apart_of_ne (by decide) (by decide) fun i hi k hk e ↦ (hm2' k hk).1 (e ▸ lineRt (hin i hi))
  · obtain ⟨hmap, hnw, hm'⟩ := msgWord hx hk hm
    refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ k hk ↦ (hm' k hk).2.1,
      fun h ↦ absurd h hborn⟩
    have hro2' : r2 ∉ B.ro := hro2.resolve_left (not_not.mpr hro)
    rcases Nat.lt_or_ge r2 14 with h2 | h2
    · -- a writable region of `.L…_13`: the frame or the cell
      have hb2' := hb2
      rw [Cut.regions_get, ← List.getElem?_take_of_lt h2, hc] at hb2'
      rcases r2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | r2
      · simp only [rsV, rsH, rs0, List.cons_append, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [e17]
        exact apart_of_ne (by decide) (by decide) fun i hi k hk e ↦
          (hm' i hi).2.2.1 (e ▸ (hx.frameByte hk).2.1)
      iterate 7 exact absurd (hroV _ (by decide)) hro2'
      · simp only [rsV, rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [hHG.2.2.2.2.1]
        exact apart_of_ne (by decide) (by decide) fun i hi k hk e ↦
          (hm' i hi).2.2.2 (e ▸ .inl (inRange_self hk))
      · rcases r2 with _ | _ | _ | _ | _ | r2
        iterate 5 exact absurd (hroV _ (by decide)) hro2'
        omega
    · rcases hreg r2 h2 b2 n2 hb2 with ⟨-, rfl, j2, hj2, rfl⟩ | ⟨-, hro2'', -⟩
      · obtain ⟨-, -, hin⟩ := lineWord hF hj2
        exact apart_of_ne (by decide) (by decide) fun i hi k hk e ↦ (hm' i hi).1 (e ▸ lineRt (hin k hk))
      · exact absurd hro2'' hro2'

end

end

end ProverX64V3Clmul.Ntt.Transpose

module

public import ProverX64V3Clmul.Ntt.Transform.ValTp
public import ProverX64V3Clmul.Ntt.Transform.ValPM
public import ProverAsm.Commit.X64.Twiddle

/-!
# The window after the transpose's dispatch

The transpose's claims (`tlmEff`) on a tiling of its tiles write every byte of the output from the message
(`runClaims_out`): byte `k` is `tlmByte … 0 k`. When the closure's captures are `transform`'s (`Call.TpCap`: the
output the window's words, a row of `num_ntts` words, `2^(N - start)` rows, the message), that is the model's
transpose (`transposeLaneMajor`): `Call.winAt_transpose` gives the window holding `prepSource`'s buffer
(`Call.s1`) from one holding `f`, the message's words in memory (`Call.MsgAt`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose ProverAsm.Model.Ntt
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters

@[expose] public section

/-! ## The claims' bytes -/

section
variable {tc : TCapture} {T : Nat}

/-- The output's words: the tiles'. -/
theorem outLen_eq (g : tc.Geometry) : tc.outLen = tc.tiles * tc.chunk := by
  obtain ⟨-, -, hm, hc, ho, -⟩ := g
  have hdv : tc.rows / tc.tileRows * tc.tileRows = tc.rows := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
  rw [ho, hc, TCapture.tiles, ← Nat.mul_assoc, hdv, Nat.mul_comm]

/-- Byte `m` of the tiles from `lo` is byte `8 · lo · chunk + m` of the tiles from `0`. -/
theorem tlmByte_shift (g : tc.Geometry) (d : DataMem) (lo m : Nat) :
    tlmByte tc d lo m = tlmByte tc d 0 (8 * (lo * tc.chunk) + m) := by
  have hcp := chunk_pos g
  unfold tlmByte
  have h1 : (8 * (lo * tc.chunk) + m) / (8 * tc.chunk) = lo + m / (8 * tc.chunk) := by
    rw [show 8 * (lo * tc.chunk) = lo * (8 * tc.chunk) by ring, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.add_comm]
  have h2 : (8 * (lo * tc.chunk) + m) / 8 % tc.chunk = m / 8 % tc.chunk := by
    rw [show 8 * (lo * tc.chunk) + m = m + 8 * (lo * tc.chunk) by ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.add_mul_mod_self_right]
  have h3 : (8 * (lo * tc.chunk) + m) % 8 = m % 8 := by
    rw [show 8 * (lo * tc.chunk) + m = m + 8 * (lo * tc.chunk) by ring, Nat.add_mul_mod_self_left]
  rw [h1, h2, h3, Nat.zero_add]

/-- `a + x - (a + y)` is `x - y`, for `y ≤ x < 2^64`. -/
theorem sub_add_add (a : BitVec 64) {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - (a + BitVec.ofNat 64 y)).toNat = x - y := by
  have e : BitVec.ofNat 64 x = BitVec.ofNat 64 y + BitVec.ofNat 64 (x - y) := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  rw [e, ← BitVec.add_assoc, BitVec.add_comm (a + BitVec.ofNat 64 y), BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The claims of a tiling from tile `lo`** leave the output's bytes below tile `lo`. -/
theorem runClaims_below (g : tc.Geometry) (hnw : NoWrap tc.out (8 * tc.outLen)) {n : Nat} :
    ∀ {lo : Nat} {cs : List Claim} {d : DataMem}, Tiles T lo n cs → ∀ {p : BitVec 64},
      p.toNat < tc.out.toNat + 8 * (lo * tc.chunk) → (runClaims (tlmEff tc) cs d).get? p = d.get? p
  | _, [], _, _, _, _ => rfl
  | lo, cl :: cs, d, ht, p, hp => by
    obtain ⟨hs, hlt, -, -, ht⟩ := ht
    have hle : lo * tc.chunk ≤ cl.stop * tc.chunk := Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    show (runClaims (tlmEff tc) cs (tlmEff tc cl d)).get? p = _
    rw [runClaims_below g hnw ht (by omega)]
    exact tlmEff_not_W g hnw fun hw ↦ by
      have := (tlmW_bounds g hnw hw).2.1
      rw [hs] at this
      omega

/-- **The claims of a tiling of the tiles from `lo`** write byte `k` of the output from tile `lo` on: the tiles'
byte (`tlmByte … 0 k`) from the message, which they do not write. -/
theorem runClaims_out (g : tc.Geometry) (hnw : NoWrap tc.out (8 * tc.outLen))
    (hap : ∀ p, InRange tc.msg (8 * tc.msgLen) p → ¬ InRange tc.out (8 * tc.outLen) p) :
    ∀ {lo : Nat} {cs : List Claim} {d : DataMem}, Tiles T lo tc.tiles cs → ∀ {k : Nat},
      8 * (lo * tc.chunk) ≤ k → k < 8 * tc.outLen →
      (runClaims (tlmEff tc) cs d).get? (tc.out + BitVec.ofNat 64 k) = some (tlmByte tc d 0 k)
  | lo, [], _, ht, k, hk, hkl => by
    have : tc.tiles * tc.chunk ≤ lo * tc.chunk := Nat.mul_le_mul_right _ ht
    rw [outLen_eq g] at hkl
    omega
  | lo, cl :: cs, d, ht, k, hk, hkl => by
    obtain ⟨hs, hlt, hle, -, ht'⟩ := ht
    have hnw' : tc.out.toNat + 8 * tc.outLen ≤ 2 ^ 64 := hnw
    have hpk : (tc.out + BitVec.ofNat 64 k).toNat = tc.out.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    show (runClaims (tlmEff tc) cs (tlmEff tc cl d)).get? _ = _
    by_cases hks : k < 8 * (cl.stop * tc.chunk)
    · rw [runClaims_below g hnw ht' (by omega)]
      have hsl : 8 * (cl.start * tc.chunk) ≤ k := by rw [hs]; exact hk
      have hsub : (tc.out + BitVec.ofNat 64 k - tc.outAddr cl.start 0).toNat = k - 8 * (cl.start * tc.chunk) := by
        unfold TCapture.outAddr
        rw [Nat.add_zero]
        exact sub_add_add _ hsl (by omega)
      have hw : tlmW tc cl (tc.out + BitVec.ofNat 64 k) := by
        refine ⟨hle, ?_⟩
        show (tc.out + BitVec.ofNat 64 k - tc.outAddr cl.start 0).toNat < _
        rw [hsub, Nat.sub_mul]
        have : cl.start * tc.chunk ≤ cl.stop * tc.chunk := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [tlmEff_W g hnw hw, hsub, tlmByte_shift g, Nat.add_sub_cancel' hsl]
    · rw [runClaims_out g hnw hap ht' (by omega) hkl]
      congr 1
      refine tlmByte_congr g (Nat.le_refl _) (by rw [Nat.sub_zero, ← outLen_eq g]; exact hkl) fun p hp ↦ ?_
      exact tlmEff_not_W g hnw fun hw ↦ hap p hp (tlmW_out g hnw hw)

end

/-! ## A tile's word -/

/-- Row `r`'s word `l`, in tiles of `tr` rows of `n` words: tile `r / tr`, its word `(r % tr) · n + l`. -/
theorem tile_index {tr n r l : Nat} (htr : 0 < tr) (hl : l < n) :
    (r * n + l) / (tr * n) = r / tr ∧ (r * n + l) % (tr * n) = r % tr * n + l := by
  have hlt : r % tr * n + l < tr * n := by
    have : r % tr + 1 ≤ tr := Nat.mod_lt _ htr
    have := Nat.mul_le_mul_right n this
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have e : r * n + l = r % tr * n + l + tr * n * (r / tr) := by
    have := Nat.mod_add_div r tr
    calc r * n + l = (r % tr + tr * (r / tr)) * n + l := by rw [this]
      _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

theorem zero_toBytes : (0 : K).toBytes = List.replicate 8 0 := by decide

/-- **A tile's word from `transform`'s message**: the message's word `(n - 1 - lane) · rows + row` of its
lanes, zero in the padding. -/
theorem tileBytes_eq {tc : TCapture} {d : DataMem} {xs : List K} (hks : KsAt d tc.msg xs)
    (hlen : tc.msgLen = xs.length) (g : tc.Geometry) {t i : Nat} (ht : t < tc.tiles) (hi : i < tc.chunk) :
    tc.tileBytes d t i = (if i % tc.rowWords < tc.pad then 0 else
      xs.getD ((tc.rowWords - 1 - i % tc.rowWords) * tc.rows + t * tc.tileRows + i / tc.rowWords) 0).toBytes := by
  unfold TCapture.tileBytes
  split
  · next hs =>
    unfold TCapture.srcIdx at hs
    simp only at hs
    split at hs
    · next hp => rw [ite_eq_left hp, zero_toBytes]
    · cases hs
  · next j hs =>
    have hj := srcIdx_lt g ht hi hs
    unfold TCapture.srcIdx at hs
    simp only at hs
    split at hs
    · cases hs
    · next hp =>
      cases hs
      rw [ite_eq_right hp]
      have hw := ProverAsm.Commit.X64.Twiddle.KsAt.word hks (by rw [← hlen]; exact hj)
      refine List.ext_getElem (by simp [bytesOf, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]) fun u hu _ ↦ ?_
      simp only [bytesOf, List.length_map, List.length_range] at hu
      have hb := hw u (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hu)
      simp only [bytesOf, List.getElem_map, List.getElem_range]
      rw [hb]
      rfl

/-! ## The model's transpose -/

/-- **The model's transpose leaves the rows past the message's.** -/
theorem transposeLaneMajor_frame (msg : Array K) (nLanes rowWords logRows firstRow : Nat) (f : Buf)
    {p l : Nat} (hp : firstRow + 2 ^ logRows ≤ p ∨ p < firstRow) :
    transposeLaneMajor msg nLanes rowWords logRows firstRow f p l = f p l := by
  obtain ⟨htr, hdvd⟩ := tileRows_dvd rowWords logRows
  unfold transposeLaneMajor
  generalize tileRows rowWords (2 ^ logRows) = tr at htr hdvd
  suffices ∀ L : List Nat, (∀ t ∈ L, t < 2 ^ logRows / tr) → ∀ f : Buf,
      L.foldl (fun f t ↦ transposeTile msg nLanes (2 ^ logRows) rowWords firstRow tr t f) f p l = f p l from
    this _ (fun t ht ↦ List.mem_range.mp ht) f
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons t L ih =>
    intro hL f
    rw [List.foldl_cons, ih (fun t' ht' ↦ hL t' (List.mem_cons_of_mem _ ht'))]
    unfold transposeTile
    refine ite_eq_right ?_
    rintro ⟨h1, h2, -⟩
    have ht := hL t List.mem_cons_self
    rcases hp with hp | hp
    · have h3 : (p - firstRow) / tr < 2 ^ logRows / tr := h2 ▸ ht
      have h4 : (p - firstRow) / tr * tr < 2 ^ logRows / tr * tr :=
        Nat.mul_lt_mul_of_pos_right h3 htr
      rw [Nat.div_mul_cancel hdvd] at h4
      have h5 : 2 ^ logRows ≤ (p - firstRow) / tr * tr := by
        have := Nat.div_mul_le_self (2 ^ logRows) tr
        have h6 : 2 ^ logRows / tr ≤ (p - firstRow) / tr := Nat.div_le_div_right (by omega)
        have := Nat.mul_le_mul_right tr h6
        rw [Nat.div_mul_cancel hdvd] at this
        exact this
      omega
    · omega

/-! ## The window -/

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The message's rows. -/
abbrev msgRows : Nat := 2 ^ (c.a.N - c.a.start)

/-- **The transpose's captures are `transform`'s**: the output the window's words, rows of `num_ntts` words,
`2^(N - start)` rows in tiles of `tileRows`, the padding the lanes beyond the message's, the message. -/
structure TpCap (tc : TCapture) : Prop where
  out : tc.out = c.a.w
  rowWords : tc.rowWords = c.a.numNtts
  rows : tc.rows = c.msgRows
  pad : tc.pad = c.a.numNtts - c.a.nLanes
  tileRows : tc.tileRows = tileRows c.a.numNtts c.msgRows
  chunk : tc.chunk = tc.tileRows * c.a.numNtts
  outLen : tc.outLen = c.a.numNtts * c.msgRows
  msg : tc.msg = c.a.msgPtr
  msgLen : tc.msgLen = c.a.msg.length

end Call

section
variable [Kraken.Labels] {c : Call}

theorem Pre.msgLen (h : Pre c) : c.a.msg.length = c.a.nLanes * c.msgRows := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := h.pre
  exact hl

theorem Pre.nLanes (h : Pre c) : 0 < c.a.nLanes ∧ c.a.nLanes ≤ c.a.numNtts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := h.pre
  exact ⟨h1, h2⟩

omit [Kraken.Labels] in
/-- **`transpose_lane_major`'s tile is at most `TILE_WORDS = 4096` words** for rows of at most `4096` words:
`tileRows n rows ≤ 2^⌊log2(4096 / n)⌋ ≤ 4096 / n`. -/
theorem tileRows_mul_le {n : Nat} (rows : Nat) (hn : n ≤ 4096) :
    ProverAsm.Model.Ntt.tileRows n rows * n ≤ 4096 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hl : 2 ^ Nat.log2 (4096 / n) ≤ 4096 / n := Nat.log2_self_le (Nat.div_pos hn hn0).ne'
  have hle : ProverAsm.Model.Ntt.tileRows n rows ≤ 4096 / n := by
    unfold ProverAsm.Model.Ntt.tileRows
    exact le_trans (Nat.min_le_left _ _) hl
  exact le_trans (Nat.mul_le_mul_right n hle) (Nat.div_mul_le_self 4096 n)

/-- **The tile `transform` passes is at most `TILE_WORDS = 4096` words**: `chunk = tileRows num_ntts rows ·
num_ntts` with `num_ntts ≤ 4096` (`Pre.num_le`). -/
theorem Call.TpCap.chunk_le (h : Pre c) {tc : TCapture} (hc : c.TpCap tc) : tc.chunk ≤ 4096 := by
  rw [hc.chunk, hc.tileRows]
  exact tileRows_mul_le _ h.num_le

/-- `transform`'s captures meet the transpose's geometry. -/
theorem Call.TpCap.geom (h : Pre c) {tc : TCapture} (hc : c.TpCap tc) : tc.Geometry := by
  obtain ⟨hl1, hl2⟩ := h.nLanes
  obtain ⟨htr, hdvd⟩ := tileRows_dvd c.a.numNtts (c.a.N - c.a.start)
  refine ⟨by rw [hc.pad, hc.rowWords]; omega, by rw [hc.tileRows]; exact htr,
    by rw [hc.rows, hc.tileRows]; exact Nat.mod_eq_zero_of_dvd hdvd, by rw [hc.chunk, hc.rowWords], by rw [hc.outLen, hc.rowWords, hc.rows], ?_,
    hc.chunk_le h⟩
  rw [hc.msgLen, h.msgLen, hc.rowWords, hc.pad, hc.rows]
  congr 1
  omega

/-- The window's words do not wrap. -/
theorem Pre.win_noWrap (h : Pre c) : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, hwin, -⟩ := h.pre
  exact hwin.2.2.2.2.2.1

/-- The message's rows fit the window's. -/
theorem Pre.msgRows_le (h : Pre c) : c.msgRows ≤ c.a.windowRows := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, h1, h2, -, hwr, -⟩ := h.pre
  have : c.a.N - c.a.start ≤ c.a.N - 1 := by omega
  have h3 : 2 ^ (c.a.N - c.a.start) ≤ 2 ^ (c.a.N - 1) := Nat.pow_le_pow_right (by decide) this
  have h4 : 2 ^ (c.a.N - 1) ≤ 2 ^ c.a.N := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  unfold Call.msgRows
  rcases hwr with hw | ⟨hw, -⟩ <;> rw [hw] <;> omega

/-- The message's words are apart from the window's. -/
theorem Pre.msg_win (h : Pre c) {q : BitVec 64} (hq : InRange c.a.msgPtr (8 * c.a.msg.length) q) :
    ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -⟩ := h.pre
  have hA := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).1).1
  have h2 : [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.a.msgPtr, 8 * c.a.msg.length)].Pairwise
      fun x y ↦ Apart x.1 x.2 y.1 y.2 :=
    hA.sublist (.cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))
  have hwr := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))).1
  have hms := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))))))).1
  have hap := (List.pairwise_cons.mp h2).1 _ List.mem_cons_self
  exact fun hw ↦ not_both_of_apart hap hwr.1 hms.1 hw hq

omit [Kraken.Labels] in
/-- The model's transpose, where the plan does not read the lanes. -/
theorem Call.s1_trans (hrl : c.plan.readsLanes = false) (f : Buf) :
    (c.s1 f).2 = transposeLaneMajor c.a.msg.toArray c.a.nLanes c.a.numNtts (c.a.N - c.a.start) c.a.firstRow f := by
  unfold Call.s1 prepSource
  rw [hrl]
  rfl

omit [Kraken.Labels] in
/-- `a + k` is not among the `n ≤ k` bytes from `a`. -/
theorem not_inRange_add (a : BitVec 64) {k n : Nat} (hk : n ≤ k) (h64 : k < 2 ^ 64) :
    ¬ InRange a n (a + BitVec.ofNat 64 k) := by
  show ¬ (a + BitVec.ofNat 64 k - a).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  omega

/-- **The window after the transpose's claims**: holding `f` before, with the message in memory, the output's
bytes the claims' and the window's others kept, it holds the model's transpose (`Call.s1`). -/
theorem Call.winAt_transpose (h : Pre c) (hrl : c.plan.readsLanes = false) {tc : TCapture} (hc : c.TpCap tc)
    {T : Nat} {f : Buf} {d0 d1 : DataMem} (hw : c.WinAt f d0) (hm : c.MsgAt d0) {cs : List Claim}
    (ht : Tiles T 0 tc.tiles cs)
    (hout : ∀ q, InRange tc.out (8 * tc.outLen) q → d1.get? q = (runClaims (tlmEff tc) cs d0).get? q)
    (hrest : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ InRange tc.out (8 * tc.outLen) q →
      d1.get? q = d0.get? q) :
    c.WinAt (c.s1 f).2 d1 := by
  have g := hc.geom h
  have hnwW := h.win_noWrap
  have hle := h.msgRows_le
  have hrows : c.a.numNtts * c.msgRows ≤ c.a.windowRows * c.a.numNtts := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hle
  have hnw : NoWrap tc.out (8 * tc.outLen) := by
    rw [hc.out, hc.outLen]; unfold NoWrap at hnwW ⊢; omega
  have hap : ∀ p, InRange tc.msg (8 * tc.msgLen) p → ¬ InRange tc.out (8 * tc.outLen) p := by
    intro p hp ho
    rw [hc.msg, hc.msgLen] at hp
    refine h.msg_win hp ?_
    rw [hc.out, hc.outLen] at ho
    unfold InRange at ho ⊢
    omega
  have htr := (tileRows_dvd c.a.numNtts (c.a.N - c.a.start)).1
  rw [Call.s1_trans hrl]
  intro r hr l hl i hi
  have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [← List.getElem?_eq_getElem hi]
  clear hi
  have hrl' : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  have hk64 : 8 * (r * c.a.numNtts + l) + i < 2 ^ 64 := by
    unfold NoWrap at hnwW; rw [Nat.add_mul, Nat.one_mul] at hrl'; omega
  have ea : off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 i =
      c.a.w + BitVec.ofNat 64 (8 * (r * c.a.numNtts + l) + i) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ea]
  by_cases hrm : r < c.msgRows
  · -- a row of the message's: the claims' bytes
    have hkl : 8 * (r * c.a.numNtts + l) + i < 8 * tc.outLen := by
      have : (r + 1) * c.a.numNtts ≤ c.msgRows * c.a.numNtts := Nat.mul_le_mul_right _ hrm
      rw [hc.outLen, Nat.mul_comm c.a.numNtts]; rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [← hc.out]
    rw [hout _ (ProverAsm.Commit.X64.inRange_add _ hkl)]
    rw [runClaims_out g hnw hap ht (by simp) hkl]
    rw [transposeLaneMajor_eq c.a.msg.toArray c.a.nLanes c.a.numNtts (c.a.N - c.a.start) c.a.firstRow f
        (c.a.firstRow + r) l (Nat.le_add_right _ _) (by unfold Call.msgRows at hrm; omega) hl,
      Nat.add_sub_cancel_left]
    -- the tile and its word
    have hn : 0 < c.a.numNtts := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
    obtain ⟨e1, e2⟩ := tile_index (r := r) htr hl
    have hk8 : (8 * (r * c.a.numNtts + l) + i) / 8 = r * c.a.numNtts + l := by omega
    have ek1 : (8 * (r * c.a.numNtts + l) + i) / (8 * tc.chunk) = r / tc.tileRows := by
      rw [← Nat.div_div_eq_div_mul, hk8, hc.chunk, hc.tileRows]; exact e1
    have ek2 : (8 * (r * c.a.numNtts + l) + i) / 8 % tc.chunk = r % tc.tileRows * c.a.numNtts + l := by
      rw [hk8, hc.chunk, hc.tileRows]; exact e2
    have ek3 : (8 * (r * c.a.numNtts + l) + i) % 8 = i := by omega
    have htl : r / tc.tileRows < tc.tiles := by
      unfold TCapture.tiles
      exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero g.2.2.1) (by rw [hc.rows]; exact hrm)
    have hil : r % tc.tileRows * c.a.numNtts + l < tc.chunk := by
      rw [hc.chunk]
      have : r % tc.tileRows + 1 ≤ tc.tileRows := Nat.mod_lt _ g.2.1
      have := Nat.mul_le_mul_right c.a.numNtts this
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hlane : (r % tc.tileRows * c.a.numNtts + l) % tc.rowWords = l := by
      rw [hc.rowWords, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    have hrow : (r % tc.tileRows * c.a.numNtts + l) / tc.rowWords = r % tc.tileRows := by
      rw [hc.rowWords, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hl, Nat.zero_add]
    have hsum : r / tc.tileRows * tc.tileRows + r % tc.tileRows = r := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod r tc.tileRows
    unfold tlmByte
    rw [Nat.zero_add, ek1, ek2, ek3, tileBytes_eq (hc.msg ▸ hm.1) hc.msgLen g htl hil, hlane, hrow,
      Nat.add_assoc, hsum, hc.pad, hc.rowWords, hc.rows]
    simp only [laneWord]
    have hx : ∀ x : K, some (x.toBytes.getD i 0) = x.toBytes[i]? := fun x ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi8)]
      rfl
    rw [hx]
    congr 2
    split_ifs
    · rfl
    · simp only [Array.getD, List.size_toArray]
      unfold Call.msgRows
      split
      · next hj => simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      · next hj => simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt hj]
  · -- a row past the message's: kept
    have hk : 8 * tc.outLen ≤ 8 * (r * c.a.numNtts + l) + i := by
      have : c.msgRows * c.a.numNtts ≤ r * c.a.numNtts := Nat.mul_le_mul_right _ (by omega)
      rw [hc.outLen, Nat.mul_comm c.a.numNtts]; omega
    rw [hrest _ (ProverAsm.Commit.X64.inRange_add _ (by rw [Nat.add_mul, Nat.one_mul] at hrl'; omega))
      (by rw [← hc.out]; exact not_inRange_add _ hk hk64),
      transposeLaneMajor_frame _ _ _ _ _ _ (.inl (by unfold Call.msgRows at hrm; omega))]
    rw [← ea, List.getElem?_eq_getElem (by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi8)]
    exact hw r hr l hl i _

end

end

end ProverX64V3Clmul.Ntt.Transform

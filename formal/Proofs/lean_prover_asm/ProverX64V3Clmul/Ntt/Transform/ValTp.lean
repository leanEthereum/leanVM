module

public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Runtime.Drain
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Ntt.Transform.ValKit
public import ProverX64V3Clmul.Ntt.Transform.ValDisp

/-!
# The transpose's job from its closure's contract

`transform`'s first dispatch (site `tpK`) runs `transpose_lane_major`'s job, whose trampoline is the closure
`TlmSpec` states. `tlm_jobSpec` makes it the pool's `JobSpec`: a claim's effect (`tlmEff`) writes its tiles'
bytes (`tileBytes`) to the output, up to worker `0`'s `SCRATCH` cell (`Same` is `SameOutside` that cell: the
closure regrows the scratch's lines, so the cell's pointer and capacity change), the job's bytes the closure's
regions (`tlmRegions`), its invariant the closure and its captures in memory (`TlmInv`), every claim ready, and
no heap. The closure's other preconditions are facts of its addresses (`TlmOk`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.DispKit (DispPost DispSite DispCtx HeadInv AtDoneK)

@[expose] public section

/-- Byte `k` of a claim's tiles from tile `lo`, from the message in `d`. -/
def tlmByte (c : TCapture) (d : DataMem) (lo k : Nat) : UInt8 :=
  (c.tileBytes d (lo + k / (8 * c.chunk)) (k / 8 % c.chunk)).getD (k % 8) 0

/-- **A claim of the transpose's job**: its tiles written to the output (nothing for a claim past the job's
tiles, which the job never makes). -/
def tlmEff (c : TCapture) (cl : Claim) (d : DataMem) : DataMem :=
  if cl.stop ≤ c.tiles then
    writeBytes d (c.outAddr cl.start 0) (tlmByte c d cl.start) (8 * ((cl.stop - cl.start) * c.chunk))
  else d

/-- Worker `0`'s `SCRATCH` cell, at the dispatcher's block of thread-local storage `tb`. -/
abbrev tlmCell (tb : BitVec 64) (off : Nat) (p : BitVec 64) : Prop :=
  InRange (scratchCell tb off) scratchCellBytes p

/-- The transpose's claims' `Same`: equal but on worker `0`'s `SCRATCH` cell. -/
def tlmSame (tb : BitVec 64) (off : Nat) (d e : DataMem) : Prop := SameOutside d e (tlmCell tb off)

section
variable [Kraken.Labels]

/-- **The transpose's job's invariant**: the `tls_index`, the closure and its captures at `a`, the output and
the message mapped. -/
def TlmInv (off : Nat) (a : BitVec 64) (c : TCapture) (d : DataMem) : Prop :=
  TlsAt d off ∧ TCaptureAt d a c ∧ Mapped d c.out (8 * c.outLen) ∧ Mapped d c.msg (8 * c.msgLen)

/-- **The transpose's closure's address facts**, at `a`, on the dispatcher's block of thread-local storage `tb`:
the geometry, the regions not wrapping, the output apart from the others and from worker `0`'s cell, the cell
apart from the GOT slots, `__cxa_thread_atexit_impl` not null, the output word-aligned. -/
structure TlmOk (tb : BitVec 64) (off : Nat) (a : BitVec 64) (c : TCapture) : Prop where
  geom : c.Geometry
  nowrap : ∀ r ∈ tlmRegions c a, NoWrap r.1 r.2
  apart : ∀ r ∈ (tlmRegions c a).tail, Apart c.out (8 * c.outLen) r.1 r.2
  cell : ∀ p, InRegions (tlmRegions c a) p → ¬ tlmCell tb off p
  cellGot : ∀ p, tlmCell tb off p → GotApart p 1
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  align : c.out.toNat % 8 = 0

end

/-! ## The tiles' bytes -/

theorem tileBytes_length (c : TCapture) (d : DataMem) (t i : Nat) : (c.tileBytes d t i).length = 8 := by
  unfold TCapture.tileBytes
  split <;> simp [bytesOf]

theorem chunk_pos {c : TCapture} (h : c.Geometry) : 0 < c.chunk := by
  obtain ⟨hp, ht, -, hc, -⟩ := h
  rw [hc]
  exact Nat.mul_pos ht (Nat.lt_of_le_of_lt (Nat.zero_le _) hp)

/-- The tiles to `hi` fit the output. -/
theorem tiles_le {c : TCapture} (h : c.Geometry) {hi : Nat} (hhi : hi ≤ c.tiles) : hi * c.chunk ≤ c.outLen := by
  obtain ⟨-, -, hm, hc, ho, -⟩ := h
  have hdv : c.rows / c.tileRows * c.tileRows = c.rows := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
  calc hi * c.chunk ≤ c.rows / c.tileRows * (c.tileRows * c.rowWords) := by
        rw [hc]; exact Nat.mul_le_mul_right _ hhi
    _ = c.outLen := by rw [ho, ← Nat.mul_assoc, hdv, Nat.mul_comm]

/-- Byte `k` of the tiles from `lo`: byte `k % 8` of word `k / 8 % chunk` of tile `lo + k / (8 · chunk)`. -/
theorem outAddr_split (c : TCapture) (lo k : Nat) :
    c.outAddr (lo + k / (8 * c.chunk)) (k / 8 % c.chunk) + BitVec.ofNat 64 (k % 8) =
      c.outAddr lo 0 + BitVec.ofNat 64 k := by
  unfold TCapture.outAddr
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  have e1 := Nat.div_add_mod (k / 8) c.chunk
  have e2 := Nat.div_add_mod k 8
  rw [Nat.div_div_eq_div_mul] at e1
  calc 8 * ((lo + k / (8 * c.chunk)) * c.chunk + k / 8 % c.chunk) + k % 8
        = 8 * (lo * c.chunk + 0) + 8 * (c.chunk * (k / (8 * c.chunk)) + k / 8 % c.chunk) + k % 8 := by ring
    _ = 8 * (lo * c.chunk + 0) + k := by rw [e1]; omega

/-- A byte of tile `t` from `lo` is a byte of the tiles from `lo`. -/
theorem inRange_tiles (c : TCapture) {lo hi t : Nat} (hlo : lo ≤ t) (hhi : t < hi) {p : BitVec 64}
    (hp : InRange (c.outAddr t 0) (8 * c.chunk) p) :
    InRange (c.outAddr lo 0) (8 * ((hi - lo) * c.chunk)) p := by
  have hp' := ProverAsm.Runtime.eq_add_off (a := c.outAddr t 0) (q := p)
  rw [← hp']
  have hj : (p - c.outAddr t 0).toNat < 8 * c.chunk := hp
  have he : c.outAddr t 0 + BitVec.ofNat 64 (p - c.outAddr t 0).toNat =
      c.outAddr lo 0 + BitVec.ofNat 64 (8 * ((t - lo) * c.chunk) + (p - c.outAddr t 0).toNat) := by
    unfold TCapture.outAddr
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hlo
    rw [Nat.add_sub_cancel_left, Nat.add_mul]
    ring
  rw [he]
  refine ProverAsm.Commit.X64.inRange_add _ ?_
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hlo
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hhi
  rw [Nat.add_sub_cancel_left, show lo + u + v + 1 - lo = u + v + 1 by omega, Nat.add_mul, Nat.add_mul,
    Nat.one_mul]
  omega

/-! ## The job -/

section
variable [Host] {rt : Runtime} {S T : Nat} {tb : BitVec 64} {off : Nat} {tbs : Nat → BitVec 64}
  {c : TCapture} {job : Job} {cell : BitVec 64}

theorem gotApart_one {a p : BitVec 64} {n : Nat} (h : GotApart a n) (hp : InRange a n p) : GotApart p 1 := by
  intro l hl i hi hin
  have h0 : (gotAddr l + BitVec.ofNat 64 i - p).toNat = 0 := by unfold InRange at hin; omega
  have he : gotAddr l + BitVec.ofNat 64 i = p := by
    have := BitVec.eq_of_toNat_eq (x := gotAddr l + BitVec.ofNat 64 i - p) (y := 0#64) (by simpa using h0)
    rw [← BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 i) p, this, BitVec.zero_add]
  exact h l hl i hi (he ▸ hp)

/-- **The transpose's job keeps the live blocks**: the pool's `JobSpec` with `tlmStack S` bytes of stack, from its
closure's contract (`TlmSpec`) on the dispatcher's block of thread-local storage, worker `0`'s, and on every claim
no block new and kept but the scratches' lines (`NewLiveIn` with none, `KeepsLiveJob`'s clause). -/
theorem tlm_keepsLive (hs : TlmSpec rt S tb off) (ok : TlmOk tb off job.data c) (htb : tbs 0 = tb)
    (hje : job.entry = Kraken.label! tlmLabel) (hjt : job.tasks = c.tiles) :
    ∀ cl, ClaimOf T job.tasks cl → ∀ σ lines, SpecOrStop job.entry
      (fun m ↦ ClaimPre (tlmStack S) job cell (TlmInv off job.data c) (InRegions (tlmRegions c job.data))
          (fun _ _ ↦ True) cl m ∧ HeapPre (tlmStack S) σ T tbs off lines (fun _ ↦ []) m ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, InRegions (tlmRegions c job.data) p ∨ scratchRet m (tlmStack S) p → OffRt σ T tbs off lines p)
      (fun m m' ↦ ∃ σ' lines', ClaimPost (tlmStack S) (tlmEff c) (tlmSame tb off) σ σ' T lines lines' cl m m' ∧
        RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' (fun _ ↦ []) m'.dmem ∧
        NewLiveIn σ σ' T lines lines' []) := by
  intro cl hcl σ lines
  rw [hje]
  rintro m ⟨⟨hdi, hsi, hdx, hsk, -, hsJ, -, ⟨hTls, hCap, hMo, hMm⟩, -, hdf⟩, -, hrt, htls, hoff⟩
  have hT0 : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) hcl.2.2
  -- the closure's precondition
  have hpre : TlmPre rt S σ T tbs off lines c m := by
    unfold TlmPre
    simp only [hdi]
    refine ⟨hdf, ⟨hsk, hrt.1, hrt.2.1, fun p hp ↦ (hoff p (.inr hp)).1, hrt.2.2, fun l hl i hi hsr ↦
        (hoff _ (.inr hsr)).2.1 l hl i hi (by unfold InRange; simp)⟩, hT0, htls, hTls, hCap, ok.geom,
      fun _ ↦ by rw [hdx, ← hjt]; exact hcl.2.1, hMo, hMm, ok.nowrap, ok.apart,
      fun r hr p hp ↦ ?_, fun i hi p hp hsr ↦ (hoff p (.inr hsr)).2.2 i hi hp, fun p hp ↦ ?_, ok.cxa, ok.align⟩
    · have hJ : InRegions (tlmRegions c job.data) p := ⟨r, hr, hp⟩
      exact ⟨fun h ↦ hsJ p h hJ, (hoff p (.inl hJ)).1, (hoff p (.inl hJ)).2.1, (hoff p (.inl hJ)).2.2⟩
    · rcases hp with hc | hl
      · exact ok.cellGot p (htb ▸ hc)
      · have hpos : 0 < (lines 0).2 := by
          have : 0 < (lineBlock (lines 0)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
          unfold lineBlock at this
          exact Nat.pos_of_mul_pos_left this
        exact gotApart_one (hrt.2.2.2.1 _ ((htls 0 hT0).2.1 hpos)) hl
  refine (hs σ T tbs lines c htb m hpre).mono fun st hpo ↦ hpo.imp_left fun ⟨hpc, hsp, hpost⟩ ↦ ⟨hpc, hsp, ?_⟩
  obtain ⟨htile, hso, ⟨σ', l0, hst, hnl⟩, hsv, hdf'⟩ := hpost
  set lines' := Function.update lines 0 l0
  set lo := cl.start
  set hi := cl.stop
  set m' := st.data
  -- the output's bound
  have hnw : NoWrap c.out (8 * c.outLen) := ok.nowrap _ List.mem_cons_self
  have hlen : 8 * ((hi - lo) * c.chunk) ≤ 2 ^ 64 := by
    have := tiles_le ok.geom (hjt ▸ hcl.2.1 : hi ≤ c.tiles)
    have : (hi - lo) * c.chunk ≤ hi * c.chunk := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold NoWrap at hnw
    omega
  have hcp := chunk_pos ok.geom
  -- worker `0`'s cell: mapped after the call
  have hcm : ∀ k < scratchCellBytes, (m'.dmem.get? (scratchCell tb off + BitVec.ofNat 64 k)).isSome := by
    intro k hk
    have := (hst.2.1 0 hT0).1.2.2.2.2.2.2.2.2.1 k hk
    rwa [htb] at this
  -- no block new and kept
  have nnl : ∀ p, ¬ NewLive σ σ' T lines lines' p := by
    rintro p ⟨b, hb, hnew, hnl', -⟩
    rcases hnl b hb hnew with h | ⟨i, hi, he⟩
    · exact absurd h List.not_mem_nil
    · exact hnl' i hi he
  let d := writeBytes (tlmEff c cl m.dmem) (scratchCell tb off)
    (fun k ↦ (m'.dmem.get? (scratchCell tb off + BitVec.ofNat 64 k)).getD 0) scratchCellBytes
  have hd : ∀ p, d.get? p = if (p - scratchCell tb off).toNat < scratchCellBytes then
      some ((m'.dmem.get? (scratchCell tb off + BitVec.ofNat 64 (p - scratchCell tb off).toNat)).getD 0)
      else (tlmEff c cl m.dmem).get? p := fun p ↦
    get?_writeBytes _ _ _ _ _ (by rw [scratchCellBytes]; omega)
  refine ⟨σ', lines', ⟨⟨d, fun p hp ↦ by rw [hd]; split; exacts [absurd ‹_› hp, rfl], fun p hp ↦ ?_⟩,
    hsv, hdf'.trans hdf⟩, hst,
    fun b hb ↦ absurd hb List.not_mem_nil, hnl⟩
  have hsc : ¬ scratch m (tlmStack S) p := fun h ↦ hp (.inl h)
  have hrm : ¬ RtMem σ T lines m.dmem p := fun h ↦ hp (.inr ⟨h, nnl p⟩)
  rw [hd]
  split
  · next hc =>
    rw [ProverAsm.Runtime.eq_add_off]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (by
      have := hcm _ hc
      rwa [ProverAsm.Runtime.eq_add_off] at this)
    rw [hv]
    rfl
  · next hc =>
    have hstop : cl.stop ≤ c.tiles := hjt ▸ hcl.2.1
    unfold tlmEff
    simp only [hstop, ↓reduceIte]
    rw [get?_writeBytes _ _ _ _ _ hlen]
    split
    · next hk =>
      set k := (p - c.outAddr lo 0).toNat
      have hpk : p = c.outAddr lo 0 + BitVec.ofNat 64 k := ProverAsm.Runtime.eq_add_off.symm
      have ht : lo + k / (8 * c.chunk) < hi := by
        have : k / (8 * c.chunk) < hi - lo :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr
            (by rw [show (hi - lo) * (8 * c.chunk) = 8 * ((hi - lo) * c.chunk) by ring]; exact hk)
        have hlh : lo < hi := hcl.1
        generalize k / (8 * c.chunk) = q at this ⊢
        omega
      have hb := htile (lo + k / (8 * c.chunk)) (by rw [hsi]; exact Nat.le_add_right _ _) (by rw [hdx]; exact ht)
        (k / 8 % c.chunk) (Nat.mod_lt _ hcp) (k % 8) (by rw [tileBytes_length]; exact Nat.mod_lt _ (by decide))
      rw [outAddr_split, ← hpk] at hb
      rw [hb, tlmByte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [tileBytes_length]; exact Nat.mod_lt _ (by decide))]
      rfl
    · next hk =>
      rw [hso p ?_]
      rintro (⟨t, h1, h2, h3⟩ | h | (h | h) | h | h)
      · rw [hsi] at h1
        rw [hdx] at h2
        exact hk (inRange_tiles c h1 h2 h3)
      · exact hsc h
      · exact hc (htb ▸ h)
      · exact hrm (.inr (.inr ⟨0, hT0, h⟩))
      · exact hrm (.inl h)
      · exact hrm (.inr (.inl h))

/-- **The transpose's job meets the pool's `JobSpec`** (`tlm_keepsLive` without its last clause). -/
theorem tlm_jobSpec (hs : TlmSpec rt S tb off) (ok : TlmOk tb off job.data c) (htb : tbs 0 = tb)
    (hje : job.entry = Kraken.label! tlmLabel) (hjt : job.tasks = c.tiles) :
    JobSpec rt (tlmStack S) T tbs off job cell (TlmInv off job.data c) (InRegions (tlmRegions c job.data))
      (fun _ _ ↦ True) (tlmEff c) (tlmSame tb off) (fun _ ↦ []) :=
  fun cl hcl σ lines m hm ↦ (tlm_keepsLive hs ok htb hje hjt cl hcl σ lines m hm).mono fun _ h ↦
    h.imp_left fun ⟨h1, h2, σ', l', h3, h4, h5, _⟩ ↦ ⟨h1, h2, σ', l', h3, h4, h5⟩

end

/-! ## The transpose's claims are race-free -/

section
variable {c : TCapture} {tb : BitVec 64} {off : Nat}

theorem inRange_add2 (a : BitVec 64) {n k i : Nat} (h : k + i < n) :
    InRange a n (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverAsm.Commit.X64.inRange_add _ h

/-- Where a tile's word sits, in bytes from the output's start, inside the output. -/
theorem outAddr_toNat (hnw : NoWrap c.out (8 * c.outLen)) {t i : Nat} (h : t * c.chunk + i < c.outLen) :
    (c.outAddr t i).toNat = c.out.toNat + 8 * (t * c.chunk + i) := by
  unfold TCapture.outAddr
  unfold NoWrap at hnw
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **A claim's writes**: its tiles' bytes in the output, for a claim of the job's tiles. -/
def tlmW (c : TCapture) (cl : Claim) (p : BitVec 64) : Prop :=
  cl.stop ≤ c.tiles ∧ InRange (c.outAddr cl.start 0) (8 * ((cl.stop - cl.start) * c.chunk)) p

/-- The bytes the claims read: the message's. -/
abbrev tlmR (c : TCapture) (_ : Claim) (p : BitVec 64) : Prop := InRange c.msg (8 * c.msgLen) p

theorem tlmW_bounds (g : c.Geometry) (hnw : NoWrap c.out (8 * c.outLen)) {cl : Claim} {p : BitVec 64}
    (h : tlmW c cl p) : cl.start < cl.stop ∧ c.out.toNat + 8 * (cl.start * c.chunk) ≤ p.toNat ∧
      p.toNat < c.out.toNat + 8 * (cl.stop * c.chunk) := by
  obtain ⟨hs, hin⟩ := h
  have hlt : cl.start < cl.stop := by
    refine Nat.lt_of_not_le fun hge ↦ ?_
    rw [Nat.sub_eq_zero_of_le hge, Nat.zero_mul, Nat.mul_zero] at hin
    exact Nat.not_lt_zero _ hin
  have hle := tiles_le g hs
  have hcp := chunk_pos g
  have hm : cl.start * c.chunk < cl.stop * c.chunk := Nat.mul_lt_mul_of_pos_right hlt hcp
  have ha := outAddr_toNat hnw (t := cl.start) (i := 0) (by omega)
  have hsub : (cl.stop - cl.start) * c.chunk = cl.stop * c.chunk - cl.start * c.chunk := Nat.sub_mul _ _ _
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [ha, hsub]; omega), ha, hsub] at hin
  exact ⟨hlt, by omega, by omega⟩

theorem tlmW_out (g : c.Geometry) (hnw : NoWrap c.out (8 * c.outLen)) {cl : Claim} {p : BitVec 64}
    (h : tlmW c cl p) : InRange c.out (8 * c.outLen) p := by
  obtain ⟨-, h1, h2⟩ := tlmW_bounds g hnw h
  have := tiles_le g h.1
  exact (ProverX64V3Clmul.Runtime.inRange_iff hnw).mpr ⟨by omega, by omega⟩

theorem tlmW_disj (g : c.Geometry) (hnw : NoWrap c.out (8 * c.outLen)) {cl cl' : Claim} {p : BitVec 64}
    (hc : RangesApart cl cl') (h : tlmW c cl p) (h' : tlmW c cl' p) : False := by
  obtain ⟨-, h1, h2⟩ := tlmW_bounds g hnw h
  obtain ⟨-, h1', h2'⟩ := tlmW_bounds g hnw h'
  rcases hc with hc | hc
  · have := Nat.mul_le_mul_right c.chunk hc
    omega
  · have := Nat.mul_le_mul_right c.chunk hc
    omega

/-- A word a tile reads is the message's. -/
theorem srcIdx_lt (g : c.Geometry) {t i j : Nat} (ht : t < c.tiles) (hi : i < c.chunk)
    (h : c.srcIdx t i = some j) : j < c.msgLen := by
  obtain ⟨hp, -, -, hc, -, hml⟩ := g
  unfold TCapture.srcIdx at h
  simp only at h
  split at h
  · cases h
  · next hl =>
    cases h
    have hrw : 0 < c.rowWords := by omega
    have hiq : i / c.rowWords < c.tileRows := (Nat.div_lt_iff_lt_mul hrw).mpr (by rw [hc] at hi; exact hi)
    have htt : (t + 1) * c.tileRows ≤ c.rows := by
      have h1 : t + 1 ≤ c.rows / c.tileRows := ht
      exact (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
    have hlane : i % c.rowWords < c.rowWords := Nat.mod_lt _ hrw
    have hmul : (c.rowWords - 1 - i % c.rowWords) * c.rows ≤ (c.rowWords - 1 - c.pad) * c.rows :=
      Nat.mul_le_mul_right _ (by omega)
    have hsplit : (c.rowWords - c.pad) * c.rows = (c.rowWords - 1 - c.pad) * c.rows + c.rows := by
      rw [show c.rowWords - c.pad = (c.rowWords - 1 - c.pad) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_mul, Nat.one_mul] at htt
    rw [hml, hsplit]
    omega

theorem tileBytes_congr (g : c.Geometry) {t i : Nat} (ht : t < c.tiles) (hi : i < c.chunk) {d d' : DataMem}
    (hag : ∀ p, InRange c.msg (8 * c.msgLen) p → d.get? p = d'.get? p) :
    c.tileBytes d t i = c.tileBytes d' t i := by
  unfold TCapture.tileBytes
  split
  · rfl
  · next j hj =>
    have hjl := srcIdx_lt g ht hi hj
    unfold bytesOf
    refine List.map_congr_left fun k hk ↦ ?_
    rw [hag _ (inRange_add2 _ (by have := List.mem_range.mp hk; omega))]

theorem tlmByte_congr (g : c.Geometry) {lo hi k : Nat} (hhi : hi ≤ c.tiles)
    (hk : k < 8 * ((hi - lo) * c.chunk)) {d d' : DataMem}
    (hag : ∀ p, InRange c.msg (8 * c.msgLen) p → d.get? p = d'.get? p) :
    tlmByte c d lo k = tlmByte c d' lo k := by
  have hcp := chunk_pos g
  unfold tlmByte
  rw [tileBytes_congr g ?_ (Nat.mod_lt _ hcp) hag]
  have : k / (8 * c.chunk) < hi - lo :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [show (hi - lo) * (8 * c.chunk) = 8 * ((hi - lo) * c.chunk) by ring]; exact hk)
  generalize k / (8 * c.chunk) = q at this ⊢
  omega

theorem tlmEff_W (g : c.Geometry) (hnw : NoWrap c.out (8 * c.outLen)) {cl : Claim} {d : DataMem}
    {p : BitVec 64} (h : tlmW c cl p) :
    (tlmEff c cl d).get? p = some (tlmByte c d cl.start (p - c.outAddr cl.start 0).toNat) := by
  obtain ⟨hs, hin⟩ := h
  have hle := tiles_le g hs
  have hlen : 8 * ((cl.stop - cl.start) * c.chunk) ≤ 2 ^ 64 := by
    have : (cl.stop - cl.start) * c.chunk ≤ cl.stop * c.chunk := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold NoWrap at hnw
    omega
  unfold tlmEff
  simp only [hs, ↓reduceIte]
  rw [get?_writeBytes _ _ _ _ _ hlen]
  simp only [show (p - c.outAddr cl.start 0).toNat < 8 * ((cl.stop - cl.start) * c.chunk) from hin, ↓reduceIte]

theorem tlmEff_not_W (g : c.Geometry) (hnw : NoWrap c.out (8 * c.outLen)) {cl : Claim} {d : DataMem}
    {p : BitVec 64} (h : ¬ tlmW c cl p) : (tlmEff c cl d).get? p = d.get? p := by
  unfold tlmEff
  by_cases hs : cl.stop ≤ c.tiles
  · have hle := tiles_le g hs
    have hlen : 8 * ((cl.stop - cl.start) * c.chunk) ≤ 2 ^ 64 := by
      have : (cl.stop - cl.start) * c.chunk ≤ cl.stop * c.chunk := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      unfold NoWrap at hnw
      omega
    simp only [hs, ↓reduceIte]
    rw [get?_writeBytes _ _ _ _ _ hlen]
    simp only [show ¬ (p - c.outAddr cl.start 0).toNat < 8 * ((cl.stop - cl.start) * c.chunk) from
      fun h' ↦ h ⟨hs, h'⟩, ↓reduceIte]
  · simp only [hs, ↓reduceIte]

theorem keccakWordAt_congr {d d' : DataMem} {a w : BitVec 64} (h : KeccakF.WordAt d a w)
    (he : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : KeccakF.WordAt d' a w :=
  fun i hi ↦ (he i (by simpa using hi)).trans (h i hi)

variable [Kraken.Labels]

/-- **The invariant reads only the closure's regions** but the output, and the output mapped. -/
theorem TlmInv.congr {a : BitVec 64} {d d' : DataMem} (h : TlmInv off a c d)
    (hag : ∀ p, InRegions (tlmRegions c a).tail p → d'.get? p = d.get? p)
    (hmo : Mapped d' c.out (8 * c.outLen)) : TlmInv off a c d' := by
  have E : ∀ r ∈ (tlmRegions c a).tail, ∀ k i, k + i < r.2 →
      d'.get? (r.1 + BitVec.ofNat 64 k + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 k + BitVec.ofNat 64 i) :=
    fun r hr k i hki ↦ hag _ ⟨r, hr, inRange_add2 _ hki⟩
  have E0 : ∀ r ∈ (tlmRegions c a).tail, ∀ i, i < r.2 →
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ hag _ ⟨r, hr, ProverAsm.Commit.X64.inRange_add _ hi⟩
  obtain ⟨⟨hm16, hnw16, hw8, hoff⟩, hcap, -, hmm⟩ := h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, crest⟩ := hcap
  have mT : (tlsIndex, 16) ∈ (tlmRegions c a).tail := by simp [tlmRegions]
  have mM : (c.msg, 8 * c.msgLen) ∈ (tlmRegions c a).tail := by simp [tlmRegions]
  have mR : ∀ r ∈ c.reads a, r ∈ (tlmRegions c a).tail := fun r hr ↦ by simp [tlmRegions, hr]
  refine ⟨⟨fun i hi ↦ by rw [E0 _ mT i hi]; exact hm16 i hi, hnw16,
      hw8.of_agree fun i hi ↦ E _ mT 8 i (by simp; omega), hoff⟩,
    ⟨keccakWordAt_congr c1 fun i hi ↦ E0 _ (mR (a, 8) (by simp [TCapture.reads])) i hi,
      keccakWordAt_congr c2 fun i hi ↦ E0 _ (mR (c.cl, 16) (by simp [TCapture.reads])) i (by simp; omega),
      keccakWordAt_congr c3 fun i hi ↦ E _ (mR (c.cl, 16) (by simp [TCapture.reads])) 8 i (by simp; omega),
      keccakWordAt_congr c4 fun i hi ↦ E0 _ (mR (c.fp, 8) (by simp [TCapture.reads])) i hi,
      keccakWordAt_congr c5 fun i hi ↦ E0 _ (mR (c.view, 24) (by simp [TCapture.reads])) i (by simp; omega),
      keccakWordAt_congr c6 fun i hi ↦ E _ (mR (c.view, 24) (by simp [TCapture.reads])) 8 i (by simp; omega),
      keccakWordAt_congr c7 fun i hi ↦ E _ (mR (c.view, 24) (by simp [TCapture.reads])) 16 i (by simp; omega),
      keccakWordAt_congr c8 fun i hi ↦ E0 _ (mR (c.cap, 56) (by simp [TCapture.reads])) i (by simp; omega),
      keccakWordAt_congr c9 fun i hi ↦ E _ (mR (c.cap, 56) (by simp [TCapture.reads])) 8 i (by simp; omega),
      keccakWordAt_congr c10 fun i hi ↦ E _ (mR (c.cap, 56) (by simp [TCapture.reads])) 16 i (by simp; omega),
      keccakWordAt_congr c11 fun i hi ↦ E _ (mR (c.cap, 56) (by simp [TCapture.reads])) 24 i (by simp; omega),
      keccakWordAt_congr c12 fun i hi ↦ E _ (mR (c.cap, 56) (by simp [TCapture.reads])) 32 i (by simp; omega),
      keccakWordAt_congr c13 fun i hi ↦ E _ (mR (c.cap, 56) (by simp [TCapture.reads])) 40 i (by simp; omega),
      keccakWordAt_congr c14 fun i hi ↦ E _ (mR (c.cap, 56) (by simp [TCapture.reads])) 48 i (by simp; omega),
      keccakWordAt_congr c15 fun i hi ↦ E0 _ (mR (c.pTileRows, 8) (by simp [TCapture.reads])) i hi,
      keccakWordAt_congr c16 fun i hi ↦ E0 _ (mR (c.pRowWords, 8) (by simp [TCapture.reads])) i hi,
      keccakWordAt_congr c17 fun i hi ↦ E0 _ (mR (c.pPad, 8) (by simp [TCapture.reads])) i hi,
      keccakWordAt_congr c18 fun i hi ↦ E0 _ (mR (c.pRows, 8) (by simp [TCapture.reads])) i hi,
      by
        have := E0 _ (mR (c.pStream, 1) (by simp [TCapture.reads])) 0 Nat.one_pos
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
        rw [this]; exact c19,
      crest⟩, hmo, fun i hi ↦ by rw [E0 _ mM i hi]; exact hmm i hi⟩

/-- **The transpose's claims meet the pool's race-free side conditions**: they allocate nothing (`Same` renames no
block, the pointer words worker `0`'s `SCRATCH` cell), write their tiles (`tlmW`), read the message, keep the
invariant (which reads none of the tiles) and every claim ready, leave no thread-local memory unstated, write
apart tiles, and commute. -/
theorem tlm_race {a cell : BitVec 64} (ok : TlmOk tb off a c)
    (hwc : ∀ i < 8, ¬ InRange c.out (8 * c.outLen) (cell + BitVec.ofNat 64 i) ∧
      ¬ InRange c.msg (8 * c.msgLen) (cell + BitVec.ofNat 64 i)) :
    UpToBlocks (tlmEff c) (tlmSame tb off) (fun _ _ ↦ False) (tlmCell tb off) ∧
      Confined (tlmEff c) (tlmW c) (tlmR c) cell ∧ InvFrame (TlmInv off a c) (tlmW c) ∧
      ReadyFrame (fun _ _ ↦ True) (tlmW c) ∧ InvSame (tlmSame tb off) (TlmInv off a c) ∧
      ReadySame (tlmSame tb off) (fun _ _ ↦ True) ∧
      FreeFrame (tlmEff c) (TlmInv off a c) (fun _ _ ↦ True) (fun _ ↦ False) ∧
      RaceFree (tlmW c) (tlmR c) (fun _ ↦ False) ∧ AtomicWords (fun _ ↦ False) ∧
      CommuteUpTo (tlmSame tb off) (tlmEff c) := by
  have g := ok.geom
  have hnw : NoWrap c.out (8 * c.outLen) := ok.nowrap _ List.mem_cons_self
  -- a byte of a region but the output is none of the output's
  have tailOut : ∀ p, InRegions (tlmRegions c a).tail p → ¬ InRange c.out (8 * c.outLen) p := by
    rintro p ⟨r, hr, hin⟩ ho
    exact not_both_of_apart (ok.apart r hr) hnw (ok.nowrap r (List.mem_of_mem_tail hr)) ho hin
  have msgTail : ∀ p, InRange c.msg (8 * c.msgLen) p → InRegions (tlmRegions c a).tail p :=
    fun p h ↦ ⟨(c.msg, 8 * c.msgLen), by simp [tlmRegions], h⟩
  have cellOff : ∀ p, InRegions (tlmRegions c a) p → ¬ tlmCell tb off p := ok.cell
  have outReg : ∀ p, InRange c.out (8 * c.outLen) p → InRegions (tlmRegions c a) p :=
    fun p h ↦ ⟨_, List.mem_cons_self, h⟩
  have tailReg : ∀ p, InRegions (tlmRegions c a).tail p → InRegions (tlmRegions c a) p :=
    fun p ⟨r, hr, h⟩ ↦ ⟨r, List.mem_of_mem_tail hr, h⟩
  have wOut := fun {cl} {p} (h : tlmW c cl p) ↦ tlmW_out g hnw h
  -- a claim's bytes from memories that agree on the message
  have effAg : ∀ cl d d', (∀ p, InRange c.msg (8 * c.msgLen) p → d.get? p = d'.get? p) →
      ∀ p, tlmW c cl p → (tlmEff c cl d).get? p = (tlmEff c cl d').get? p := fun cl d d' hag p hw ↦ by
    rw [tlmEff_W g hnw hw, tlmEff_W g hnw hw, tlmByte_congr g hw.1 hw.2 hag]
  -- a claim leaves the message
  have effMsg : ∀ cl d p, InRange c.msg (8 * c.msgLen) p → (tlmEff c cl d).get? p = d.get? p :=
    fun cl d p hm ↦ tlmEff_not_W g hnw fun hw ↦ tailOut p (msgTail p hm) (wOut hw)
  refine ⟨⟨fun _ _ _ ↦ rfl, fun _ _ h p hp ↦ (h p hp).symm, fun _ _ _ h1 h2 p hp ↦ (h2 p hp).trans (h1 p hp),
      fun cl d d' h p hp ↦ ?_, fun _ _ h p _ _ hp ↦ (h p hp).symm⟩,
    ⟨fun cl d p hp ↦ tlmEff_not_W g hnw hp, fun cl d d' hag p hw ↦ effAg cl d d' (fun q hq ↦ hag q (.inl hq)) p hw,
      fun cl i hi ↦ ⟨fun hw ↦ (hwc i hi).1 (wOut hw), (hwc i hi).2⟩⟩,
    fun d d' h hk hs ↦ h.congr (fun p hp ↦ hs p fun ⟨cl, hw⟩ ↦ tailOut p hp (wOut hw))
      fun i hi ↦ hk _ (h.2.2.1 i hi),
    fun _ _ _ _ _ _ ↦ trivial,
    fun d d' hs h ↦ h.congr (fun p hp ↦ hs p (cellOff p (tailReg p hp)))
      fun i hi ↦ by rw [hs _ (cellOff _ (outReg _ (ProverAsm.Commit.X64.inRange_add _ hi)))]; exact h.2.2.1 i hi,
    fun _ _ _ _ _ ↦ trivial, freeFrame_none _ _ _,
    fun cl cl' hc p hw hr ↦ hr.elim (fun hm ↦ tailOut p (msgTail p hm) (wOut hw))
      fun hw' ↦ tlmW_disj g hnw hc.2 hw hw',
    fun _ h ↦ h.elim, fun cl cl' hc d p _ ↦ ?_⟩
  · by_cases hw : tlmW c cl p
    · rw [effAg cl d' d (fun q hq ↦ h q (cellOff q (tailReg q (msgTail q hq)))) p hw]
    · rw [tlmEff_not_W g hnw hw, tlmEff_not_W g hnw hw, h p hp]
  · -- concurrent claims write apart tiles and read the message neither writes
    have hm : ∀ cl'' d, ∀ q, InRange c.msg (8 * c.msgLen) q → (tlmEff c cl'' d).get? q = d.get? q :=
      fun cl'' d q hq ↦ effMsg cl'' d q hq
    by_cases hw : tlmW c cl p
    · have hw' : ¬ tlmW c cl' p := fun h' ↦ tlmW_disj g hnw hc.2 hw h'
      rw [tlmEff_not_W g hnw hw', effAg cl _ _ (fun q hq ↦ hm cl' d q hq) p hw]
    · by_cases hw' : tlmW c cl' p
      · rw [tlmEff_not_W g hnw hw, effAg cl' _ _ (fun q hq ↦ (hm cl d q hq).symm) p hw']
      · rw [tlmEff_not_W g hnw hw, tlmEff_not_W g hnw hw', tlmEff_not_W g hnw hw', tlmEff_not_W g hnw hw]

end


/-! ## The transpose's dispatch -/

/-- The transpose's output's bytes: the output and worker `0`'s `SCRATCH` cell. -/
def tlmBf (c : TCapture) (tb : BitVec 64) (off : Nat) (q : BitVec 64) : Prop :=
  InRange c.out (8 * c.outLen) q ∨ tlmCell tb off q

section
variable [Host] {rt : Runtime} {S T : Nat} {tb : BitVec 64} {off : Nat} {tbs : Nat → BitVec 64}
  {c : TCapture} {job : Job} {cell : BitVec 64} {w0 : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **`drain`'s contract at the transpose's site**, from the pool's for race-free jobs and the closure's
(`TlmSpec`), for a `WORKER_ID` cell off the output and the message. -/
theorem tp_drain (hd : DrainSpecRaceFree rt (tlmStack S) cell off) (hs : TlmSpec rt S tb off)
    (ok : TlmOk tb off job.data c)
    (hwc : ∀ i < 8, ¬ InRange c.out (8 * c.outLen) (cell + BitVec.ofNat 64 i) ∧
      ¬ InRange c.msg (8 * c.msgLen) (cell + BitVec.ofNat 64 i))
    (htb : tbs 0 = tb) (hje : job.entry = Kraken.label! tlmLabel) (hjt : job.tasks = c.tiles) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre (tlmStack S) T job cell 0 w0 m ∧
        DrainIn rt (tlmStack S) T tbs off job (TlmInv off job.data c) (InRegions (tlmRegions c job.data))
          (fun _ _ ↦ True) (fun _ ↦ []) (tlmBf c tb off) σ lines m)
      (fun m m' ↦ DispPost (tlmStack S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (tlmBf c tb off) rt σ T tbs off lines
        (JobVal T job.tasks (tlmEff c) (tlmSame tb off) (tlmBf c tb off) (fun _ ↦ False) tbs off (fun _ ↦ [])
          (KeepsLiveJob rt (tlmStack S) T tbs off job cell (TlmInv off job.data c)
            (InRegions (tlmRegions c job.data)) (fun _ _ ↦ True) (tlmEff c) (tlmSame tb off) (fun _ ↦ [])))
        m m') := by
  obtain ⟨hu, hcf, hif, hrf, his, hrs, hff, hrace, hat, hcom⟩ := tlm_race ok hwc
  have hnw : NoWrap c.out (8 * c.outLen) := ok.nowrap _ List.mem_cons_self
  exact kit_drain hd hu (tlm_jobSpec hs ok htb hje hjt) (fun _ _ _ ↦ rfl) hcf hif hrf his hrs hff hrace hat hcom
    fun q hq ↦ ⟨fun _ hw ↦ hq (.inl (tlmW_out ok.geom hnw hw)), id, fun _ h ↦ h, fun h ↦ hq (.inr h)⟩

end

section
variable [Host] {cc : Call} {K : DispSite} {k : Nat} {kc : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop} {bs : List Nat} {d0 : MachineData}
  {st : MachineState} {n : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop}

/-- **Across a dispatch the kit runs on a job whose claims keep the live blocks** (`JobVal` with `Keep`): the
facts so far and the job's heap, at the runtime the dispatch leaves. -/
theorem Call.DoneAt.kitJob (h : Pre cc) (hJm : ∀ p, cc.J p → (cc.m0.dmem.get? p).isSome) (hkc : cc.KitCtx kc)
    (hd : cc.DoneAt bs σc lines d0) (hJH : cc.HeapAt σc lines d0) (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines Bf (JobVal cc.T n eff Same Bf Free cc.sc.tbs cc.sc.off H Keep) d0 σ' lines' st)
    (hKeep : Keep) (hStk : ∀ q, K.Stk kc q → scratch cc.m0 cc.S q)
    (hBf : ∀ q, Bf q → cc.Wr q ∨ ∃ i < cc.T, InRange (scratchCell (cc.sc.tbs i) cc.sc.off) scratchCellBytes q) :
    cc.DoneAt bs σ' lines' st.data ∧ cc.HeapAt σ' lines' st.data :=
  let ⟨_, _, hv, _⟩ := hA.eff
  hd.kit h hJm hkc hJH hI hA hStk hBf (hv.2.2 hKeep)

/-- **Across the transpose's dispatch**, its output in the window `transform` writes and worker `0`'s cell its
`SCRATCH` cell. -/
theorem Call.DoneAt.tp {c : TCapture} {tb : BitVec 64} (h : Pre cc) (hJm : ∀ p, cc.J p → (cc.m0.dmem.get? p).isSome)
    (hkc : cc.KitCtx kc) (hd : cc.DoneAt bs σc lines d0) (hJH : cc.HeapAt σc lines d0)
    (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines (tlmBf c tb cc.sc.off)
      (JobVal cc.T n eff Same (tlmBf c tb cc.sc.off) Free cc.sc.tbs cc.sc.off H Keep) d0 σ' lines' st)
    (hKeep : Keep) (hStk : ∀ q, K.Stk kc q → scratch cc.m0 cc.S q)
    (hout : ∀ q, InRange c.out (8 * c.outLen) q → cc.Wr q) (htb : cc.sc.tbs 0 = tb) (hT : 0 < cc.T) :
    cc.DoneAt bs σ' lines' st.data ∧ cc.HeapAt σ' lines' st.data :=
  hd.kitJob h hJm hkc hJH hI hA hKeep hStk fun q hq ↦
    hq.elim (fun ho ↦ .inl (hout q ho)) fun hc ↦ .inr ⟨0, hT, htb ▸ hc⟩

end

end

end ProverX64V3Clmul.Ntt.Transform

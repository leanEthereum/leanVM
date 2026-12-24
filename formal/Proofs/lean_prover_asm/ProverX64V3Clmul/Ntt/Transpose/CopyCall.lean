module

public import ProverX64V3Clmul.Ntt.Transpose.OutFacts

/-!
# `transpose_lane_major`'s task closure: a `memcpy` of the tile to the output

The copy out writes tile `t` (ghost `30`) from the buffer (ghost `54`) to the output by `memcpy`
calls and, on the stream path, 64-byte blocks. `PC x g d o`: the lane loop's facts at the copy out
and the tile's bytes `[0, o)` in the output (`Copied`). `copy_call`: a `memcpy` of the tile's bytes
`[o, o + n)`, from any cut whose regions miss them, to a cut of `.L…_13`'s regions; during the call
the bytes it writes are outer memory (`At2.reOut`), after it the heap part's (`Hd`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Byte `j` of tile `t`. -/
def tileByte (x : Ctx) (t j : Nat) : UInt8 := (x.c.tileBytes x.m0.dmem t (j / 8)).getD (j % 8) 0

/-- Tile `t`'s bytes `[0, o)` in the output. -/
def Copied (x : Ctx) (t o : Nat) (d : DataMem) : Prop :=
  ∀ j < o, d.get? (x.c.outAddr t 0 + BitVec.ofNat 64 j) = some (tileByte x t j)

/-- **At the copy out**: the lane loop's facts at its end, and tile `t`'s bytes `[0, o)` in the
output. -/
def PC [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) (o : Nat) : Prop :=
  TS x g d ∧ ∃ l len, RtIn x.scr d l len (2 ^ 64 - 1) ∧ x.c.chunk ≤ 8 * len ∧ g 54 = l.1 ∧
    Filled x (g 54) (g 30).toNat x.c.rowWords d.dmem ∧ Copied x (g 30).toNat o d.dmem

end

public section

section
variable [Kraken.Labels] {x : Ctx}

/-- Tile `t`'s byte `j` in the output: its address, the tile within the output. -/
theorem tile_toNat (hx : Ok x) {t : Nat} (hlo : (reg x.m0 .rsi).toNat ≤ t) (ht : t < (reg x.m0 .rdx).toNat)
    (j : Nat) :
    (x.c.outAddr t 0 + BitVec.ofNat 64 j).toNat = (x.c.out.toNat + 8 * (t * x.c.chunk) + j) % 2 ^ 64 ∧
      x.c.out.toNat + 8 * (t * x.c.chunk) + 8 * x.c.chunk ≤ 2 ^ 64 := by
  have hle := hx.tile_le ht hlo
  have hnw := hx.noWrapR _ out_mem'
  unfold NoWrap at hnw
  dsimp only at hnw
  rw [Nat.mul_comm x.c.chunk t] at hle
  unfold TCapture.outAddr
  rw [ProverAsm.Runtime.add_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  generalize t * x.c.chunk = q at *
  refine ⟨by simp only [Nat.add_zero, Nat.add_assoc], ?_⟩
  have : q * 8 + x.c.chunk * 8 ≤ x.c.outLen * 8 := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hle
  omega

/-- The output tile's address is word-aligned. -/
theorem tile_align (hx : Ok x) {t : Nat} (hlo : (reg x.m0 .rsi).toNat ≤ t) (ht : t < (reg x.m0 .rdx).toNat) :
    (x.c.outAddr t 0).toNat % 8 = 0 := by
  have h := (tile_toNat hx hlo ht (0)).1
  rw [BitVec.add_zero] at h
  have ha : x.c.out.toNat % 8 = 0 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [h]
  omega

/-- The buffer's byte `j` is the tile's. -/
theorem Filled.byte {b : BitVec 64} {t : Nat} {d : DataMem} (h : Filled x b t x.c.rowWords d)
    (hrw : 0 < x.c.rowWords) {j : Nat} (hj : j < 8 * x.c.chunk) :
    d.get? (b + BitVec.ofNat 64 j) = some (tileByte x t j) := by
  have hb := h (j / 8) (by omega) (Nat.mod_lt _ hrw) (j % 8) (by rw [tileBytes_length]; omega)
  rw [ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at hb
  rw [hb, tileByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]

omit [Kraken.Labels] in
/-- The whole tile copied: its words in the output. -/
theorem Copied.words {t : Nat} {d : DataMem} (h : Copied x t (8 * x.c.chunk) d) :
    ∀ i < x.c.chunk, BytesAt d (x.c.outAddr t i) (x.c.tileBytes x.m0.dmem t i) := fun i hi j hj ↦ by
  rw [tileBytes_length] at hj
  have e : x.c.outAddr t i + BitVec.ofNat 64 j = x.c.outAddr t 0 + BitVec.ofNat 64 (8 * i + j) := by
    unfold TCapture.outAddr
    rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
    congr 2
    omega
  rw [e, h _ (by omega), tileByte, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]

/-- **The tiles before `t` stay done** under writes on the call's stack or in tile `t`. -/
theorem Done.transOut (hx : Ok x) {t : Nat} (hlo : (reg x.m0 .rsi).toNat ≤ t)
    (ht : t < (reg x.m0 .rdx).toNat) {d d' : DataMem} (h : Done x t d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W)
    (hW : ∀ a, W a → scratchRet x.m0 x.n a ∨ InRange (x.c.outAddr t 0) (8 * x.c.chunk) a) :
    Done x t d' := fun t' h1 h2 i hi j hj ↦ by
  rw [tileBytes_length] at hj
  have hin := hx.outByte h1 h2 (Nat.le_of_lt ht) hi hj
  refine (hs _ fun hw ↦ ?_).trans (h t' h1 h2 i hi j (by rw [tileBytes_length]; exact hj))
  rcases hW _ hw with h' | h'
  · exact (outByte_off hx hin).1 h'
  · obtain ⟨e0, hnw⟩ := tile_toNat hx hlo ht (0)
    rw [BitVec.add_zero] at e0
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e0] at h'
    obtain ⟨e1, -⟩ := tile_toNat hx h1 (Nat.lt_trans h2 ht)
      (8 * i + j)
    have e : x.c.outAddr t' i + BitVec.ofNat 64 j = x.c.outAddr t' 0 + BitVec.ofNat 64 (8 * i + j) := by
      unfold TCapture.outAddr
      rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
      congr 2
      omega
    rw [e, e1] at h'
    have hle : t' * x.c.chunk + x.c.chunk ≤ t * x.c.chunk := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
    omega

/-- The facts at the copy out stay under writes on the call's stack or in tile `t` past its bytes
`[0, o)`, given the new bytes. -/
theorem PC.transOut (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} {o o' : Nat} (h : PC x g d o)
    (ho' : o' ≤ 8 * x.c.chunk)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → scratchRet x.m0 x.n a ∨
      ∃ j, o ≤ j ∧ j < 8 * x.c.chunk ∧ a = x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 j)
    (hnew : ∀ j, o ≤ j → j < o' → d'.dmem.get? (x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 j) =
      some (tileByte x (g 30).toNat j))
    (hdf : d'.df = d.df) : PC x g d' o' := by
  obtain ⟨⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf0⟩, l, len, hIn, hle, e54, hfill, hcop⟩ := h
  obtain ⟨_, _, hF, _, hR, -⟩ := id hIn
  have h0 := hx.tlsT
  have hW' : ∀ a, W a → scratchRet x.m0 x.n a ∨ InRange (x.c.outAddr (g 30).toNat 0) (8 * x.c.chunk) a :=
    fun a ha ↦ (hW a ha).imp id fun ⟨j, _, hj, e⟩ ↦ e ▸ inRange_self hj
  have hout : ∀ a, W a → scratchRet x.m0 x.n a ∨ InRange x.c.out (8 * x.c.outLen) a := fun a ha ↦
    (hW' a ha).imp id (OutTile.out hx hlo hhi)
  refine ⟨⟨hHG, hVG, hlo, hhi, hdone.transOut hx hlo hhi hs hW', hmo.transOut hx hs hout,
    hdf.trans hdf0⟩, l, len, RtIn.frameOut hx hIn hk hs hout, hle, e54, fun i hi hl j hj ↦ ?_, fun j hj ↦ ?_⟩
  · refine (hs _ fun hw ↦ ?_).trans (hfill i hi hl j hj)
    have hline : InRange (lineBlock l).1 (lineBlock l).2 (g 54 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
      rw [e54, ProverAsm.Runtime.add_ofNat_add]
      rw [tileBytes_length] at hj
      have := hF.2.2.2.1.2
      exact InRange.mono (inRange_self (n := 8 * x.c.chunk) (by omega))
        (by unfold lineBlock lineBytes; dsimp only; omega)
    have hrt := hR.2.1 0 h0 _ (by rw [(show x.scr.linesW _ 0 = _ from ScrCtx.linesW_self)]; exact hline)
    rcases hout _ hw with h' | h'
    · exact hx.scr.stackNotRtMem h' hrt
    · exact (outByte_off hx h').2.1 hrt
  · by_cases hjo : j < o
    · refine (hs _ fun hw ↦ ?_).trans (hcop j hjo)
      rcases hW _ hw with h' | ⟨j', hj', hj'8, e⟩
      · exact (outByte_off hx (OutTile.out hx hlo hhi (inRange_self (n := 8 * x.c.chunk) (by omega)))).1 h'
      · have e1 := (tile_toNat hx hlo hhi (j)).1
        have e2 := tile_toNat hx hlo hhi (j')
        have := congrArg BitVec.toNat e
        omega
    · exact hnew j (by omega) hj

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A `memcpy` of tile `t`'s bytes `[o, o + n)`** from the buffer to the output, at a call leaf of
a cut `A` whose regions miss them, to a cut `B` of `.L…_13`'s regions. -/
theorem copy_call (hx : Ok x) (hcpy : MemcpySpec x.S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) A P g st) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ [] [] A B 14 S lim [] [] = true)
    (hBr : B.rs.length = 14) (hBb : B.born = []) (hBbd : B.bounds = [])
    (e30 : ∀ d, gC σ [] [] (A.envAt k g st.data) d 30 = g 30)
    {o n : Nat} (hon : o + n ≤ 8 * x.c.chunk) (hrsp : rspOf st1.data = x.fb)
    (hrdi : reg st1.data .rdi = x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o)
    (hrsi : reg st1.data .rsi = g 54 + BitVec.ofNat 64 o) (hrdx : (reg st1.data .rdx).toNat = n)
    (hP1 : PC x g st1.data o)
    (hreg : ∀ r b m, (A.envAt k g st.data).regions[r]? = some (b, m) → ∀ i < m,
      ¬ InRange (x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o) n (b + BitVec.ofNat 64 i) ∧
        (r ∈ A.born → ¬ scratchRet x.m0 x.n (b + BitVec.ofNat 64 i)))
    (hcov : ∀ d : MachineData, ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ Hd x g a →
      InLim (B.envAt k (gC σ [] [] (A.envAt k g st.data) d) d) B.dirty a ∨
        Hd x (gC σ [] [] (A.envAt k g st.data) d) a ∨ x.Out a ∨ Unm x.m0 a)
    (hal : ∀ d : MachineData, MemOk x d.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ [] [] (A.envAt k g st.data) d) d) =
        (B.envAt k (gC σ [] [] (A.envAt k g st.data) d) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP' : ∀ d : MachineData, PC x g d (o + n) → P' (gC σ [] [] (A.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) B P' g' st2) st1 := by
  let env := A.envAt k g st.data
  set dst := x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o with hdst
  have hP1' := hP1
  obtain ⟨⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩, l, len, hIn, hle, e54, hfill, hcop⟩ := hP1'
  obtain ⟨σr, hrt, hF, -, hR, -⟩ := id hIn
  have h0 := hx.tlsT
  have hk : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hpad, htr, -, hch, -⟩ := hx.2.2.2.2.2.2.1
  have hrw : 0 < x.c.rowWords := by omega
  have hC : 0 < x.c.chunk := hch ▸ Nat.mul_pos htr hrw
  have hlen : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  obtain ⟨e0, hnwT⟩ := tile_toNat hx hlo hhi (0)
  rw [BitVec.add_zero] at e0
  have edst : ∀ i ≤ n, (dst + BitVec.ofNat 64 i).toNat =
      (x.c.out.toNat + 8 * ((g 30).toNat * x.c.chunk) + (o + i)) % 2 ^ 64 := fun i hi ↦ by
    show (x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = _
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (tile_toNat hx hlo hhi (o + i)).1
  have hdstT : ∀ i < n, InRange (x.c.outAddr (g 30).toNat 0) (8 * x.c.chunk) (dst + BitVec.ofNat 64 i) := fun i hi ↦ by
    show InRange _ _ (x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_self (by omega)
  have hdstO : ∀ i < n, InRange x.c.out (8 * x.c.outLen) (dst + BitVec.ofNat 64 i) := fun i hi ↦
    OutTile.out hx hlo hhi (hdstT i hi)
  have hW_dst : ∀ a, InRange dst n a → ∃ i < n, a = dst + BitVec.ofNat 64 i := fun a h ↦
    ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
  have hsrc : ∀ i < n, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)
  have hsrcRt : ∀ i < n, RtMem x.σ0 x.T x.lines x.m0.dmem (l.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ hR.2.1 0 h0 _ (by rw [(show x.scr.linesW _ 0 = _ from ScrCtx.linesW_self)]; exact hsrc i hi)
  have hpre := RtPre.mono (hx.scr.rtPreCall hrt hR.2.2.2.1 hk hrsp) (S' := x.S) (Nat.le_add_right _ _)
  have hrsp8 : ∀ j < 8, scratchRet x.m0 x.n (rspOf st1.data + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hrsp]; exact (hx.frameByte (i := j) (by omega)).2.1
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data x.S ∧ st1.data.df = false := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hpre.1, hdf⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      exact fun i hi ↦ hk _ (mapped_of_inRange hx.2.2.2.2.2.2.2.2.1 (hdstO i hi))
    · show Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrsi, hrdx, e54]
      intro i hi
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hF.2.2.2.2.2.2.2.1 _ (by unfold lineBytes; omega)
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap
      have := edst 0 (Nat.zero_le _)
      rw [BitVec.add_zero] at this
      rw [this]; omega
    · show NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrsi, hrdx, e54]
      unfold NoWrap
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have := (l.1 + BitVec.ofNat 64 o).isLt; omega
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx, hrsi, e54]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · unfold Apart; omega
      have ha := apart_of_ne (a := x.c.outAddr (g 30).toNat 0) (n := 8 * x.c.chunk) (b := l.1) (m := 64 * l.2)
        (by omega) (by omega) fun i hi j hj he ↦
          (outByte_off hx (OutTile.out hx hlo hhi (inRange_self hi))).2.1
            (he ▸ hR.2.1 0 h0 _ (by rw [(show x.scr.linesW _ 0 = _ from ScrCtx.linesW_self)]; exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)))
      have e1 := edst 0 (Nat.zero_le _)
      rw [BitVec.add_zero] at e1
      unfold Apart at ha ⊢
      rw [e1, toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx]
      have ha := apart_of_ne (a := x.c.outAddr (g 30).toNat 0) (n := 8 * x.c.chunk) (b := rspOf st1.data) (m := 8)
        (by omega) (by decide) fun i hi j hj he ↦
          (outByte_off hx (OutTile.out hx hlo hhi (inRange_self hi))).1 (he ▸ hrsp8 j hj)
      have e1 := edst 0 (Nat.zero_le _)
      rw [BitVec.add_zero] at e1
      unfold Apart at ha ⊢
      rw [e1]
      omega
  have hPC2 : ∀ d2 : MachineData, ∀ {dm : DataMem}, SameOutside st1.data.dmem d2.dmem
      (fun a ↦ InRange dst n a ∨ scratch st1.data x.S a) → Kept st1.data.dmem d2.dmem →
      d2.df = false → SameOutside dm d2.dmem (scratch st1.data x.S) →
      BytesAt dm dst (bytesOf st1.data.dmem (g 54 + BitVec.ofNat 64 o) n) → PC x g d2 (o + n) := by
    intro d2 dm hs hk2 hdf2 hsc hby
    refine hP1.transOut hx hon hk2 hs (fun a h ↦ ?_) (fun j hj1 hj2 ↦ ?_) (hdf2.trans hdf.symm)
    · rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := hW_dst a h
        refine .inr ⟨o + i, by omega, by omega, ?_⟩
        show x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = _
        rw [ProverAsm.Runtime.add_ofNat_add]
      · exact .inl (hx.calleeS hrsp h).2
    · have hb := hby (j - o) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
      rw [show dst + BitVec.ofNat 64 (j - o) = x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 j by
        show x.c.outAddr (g 30).toNat 0 + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) = _
        rw [ProverAsm.Runtime.add_ofNat_add, show o + (j - o) = j by omega]] at hb
      rw [hsc _ fun h ↦ (outByte_off hx (OutTile.out hx hlo hhi (inRange_self (n := 8 * x.c.chunk)
        (by omega)))).1 (hx.calleeS hrsp h).2, hb]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [ProverAsm.Runtime.add_ofNat_add, show o + (j - o) = j by omega, hfill.byte hrw (by omega),
        Option.getD_some]
  let Out' : BitVec 64 → Prop := fun a ↦ x.Out a ∨ InRange dst n a
  have hA' : At2 k x.m0 176 Out' (Hd x) A P g st :=
    hA.reOut (fun a h ↦ h.imp id .inl)
      (fun r b m hb hr i hi h ↦ h.elim (hA.outer r b m hb hr i hi) (hreg r b m hb i hi).1)
      (fun _ a h ↦ .inl h) hA.p
  have hcall := At2.call (H' := Hd x) (P' := P') hA' hm hpc hcpy hPc rfl (σ := σ) (res := []) (resM := [])
    (p := 14) (lim := lim) (clim := []) (cp := [])
    (Rc := fun a ↦ scratch st1.data x.S a ∨ InRange dst n a) hok
    fun st2 ⟨⟨⟨dm, ⟨_, hby, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ ↦ by
      rw [hrdi, hrdx] at hso
      rw [hrdi, hrdx, hrsi] at hby
      have hsame : SameOutside st1.data.dmem st2.data.dmem
          (fun a ↦ InRange dst n a ∨ scratch st1.data x.S a) :=
        fun a ha ↦ (hsc a fun h ↦ ha (.inr h)).trans (hso a fun h ↦ ha (.inl h))
      have hscr : ∀ a, scratch st1.data x.S a → scratchRet x.m0 x.n a := fun a h ↦ (hx.calleeS hrsp h).2
      refine ⟨⟨hsame.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b m hr i hi h ↦ ?_, hkept,
          fun r hr ↦ hsaved.1 r hr⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      rotate_left 3
      · exact fun c hc ↦ absurd hc List.not_mem_nil
      · exact fresh2_none (by rw [hBr])
      · exact hal st2.data (hPC2 st2.data hsame hkept hdf2 hsc hby).1.2.2.2.2.2.1
      · intro q hq; rw [hBbd] at hq; cases hq
      · exact fun a h ↦ (hcov st2.data a h).imp id fun h ↦ h.imp id fun h ↦ h.elim (.inl ∘ .inl) .inr
      · exact hP' _ (hPC2 st2.data hsame hkept hdf2 hsc hby)
      · rcases h with h | h
        · exact .inr (.inl (.inr h))
        · exact .inr (.inl (.inl h))
      · rcases h with h | h
        · exact .inl (.inl (.inl (hx.calleeS hrsp h).1))
        · exact .inl (.inr h)
      · rcases h with h | h
        · by_cases hb : r ∈ A.born
          · exact (hreg r b m hr i hi).2 hb (hx.calleeS hrsp h).2
          · exact hA'.outer r b m hr hb i hi (.inl (.inl (hx.calleeS hrsp h).1))
        · exact (hreg r b m hr i hi).1 h
  refine hcall.mono fun st2 h ↦ ⟨_, h.reOut (fun a h' ↦ ?_)
    (fun r b m hb hr i hi ho ↦ h.outer r b m hb hr i hi (.inl ho)) (fun h' ↦ absurd hBb h') h.p⟩
  rcases h' with h' | h' | h'
  · exact .inl h'
  · exact .inr h'
  · refine .inl (.inr ?_)
    obtain ⟨i, hi, rfl⟩ := hW_dst a h'
    show InRange (x.c.outAddr (gC σ [] [] env st2.data 30).toNat 0) _ _
    rw [e30]
    exact hdstT i hi
end

end

end ProverX64V3Clmul.Ntt.Transpose

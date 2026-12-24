module

public import ProverAsm.Layout.FillJob.Tramp.Copy
public import ProverAsm.Witness.X64.Lanes.CommitFacts

/-!
# The fills' trampolines: a column's head and its copy

At a column's head (`c761`) the code reads the column's entry of the windows' array: its tag byte (`colTag`, `0` for
an empty window) and the window's address (`colWin`). A window of the height gets its head copied by `memcpy`: the
bytes up to the next 64-byte boundary of its task's rows, at most `8 L` (`c761_copy`), to `c786`.

The head's values (`eval_dst`, `eval_head`, `eval_src`): the destination `dstOf t c`, the head's length
`min (8 L) (hOf dst)`, the source `srcOf c`.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (Copied eq_add_of_inRange)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

public section

/-! ## Arithmetic -/

/-- The bytes from `D` to the next 64-byte boundary, as the code computes them. -/
theorem align_sub (D : BitVec 64) :
    (((BitVec.ofNat 64 63 + D) &&& BitVec.ofNat 64 m64) - D).toNat = hOf D.toNat := by
  have h := ProverAsm.Witness.X64.Lanes.and_m64 (BitVec.ofNat 64 63 + D)
  rw [show ProverAsm.Witness.X64.Lanes.M64 = m64 from rfl] at h
  rw [BitVec.toNat_sub, h, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := D.isLt
  unfold hOf
  omega

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

theorem eval_t32 {env : Env} {t : Nat} (h : env.vars 25 = BitVec.ofNat 64 t) (ht : 32 * t < 2 ^ 64) :
    t32.eval env = BitVec.ofNat 64 (32 * t) := by
  simp only [t32, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 by decide, shl_lit, toNat_ofNat_lt (by omega)]
  rfl

/-- **The head's length**: `min (8 L) (hOf dst)`. -/
theorem eval_head {env : Env} {D : BitVec 64} (hd : dstS.eval env = D) {L : Nat} (h39 : env.vars 39 = BitVec.ofNat 64 L)
    (hL : L < 2 ^ 64) : (headS.eval env).toNat = min L (hOf D.toNat) := by
  have hal : BinOp.apply .sub .W64 (alS.eval env) (dstS.eval env) =
      ((BitVec.ofNat 64 63 + D) &&& BitVec.ofNat 64 m64) - D := by
    simp only [alS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hd]
  have hs := align_sub D
  show (Sym.eval env (.ite (.cmp .ult .W64 (.var 39) (.bin .sub .W64 alS dstS)) (.var 39)
    (.bin .sub .W64 alS dstS))).toNat = _
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  rw [hal, h39]
  split
  · next hlt =>
    rw [toNat_ofNat_lt hL]
    simp only [BitVec.ult, toNat_ofNat_lt hL, hs, decide_eq_true_eq] at hlt
    omega
  · next hlt =>
    rw [hs]
    simp only [BitVec.ult, toNat_ofNat_lt hL, hs, decide_eq_true_eq] at hlt
    omega

/-- **The rest's length**: `8 L` less the head's. -/
theorem eval_rest {env : Env} {D : BitVec 64} (hd : dstS.eval env = D) {L : Nat}
    (h39 : env.vars 39 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) :
    (restS.eval env).toNat = L - min L (hOf D.toNat) := by
  have hh := eval_head hd h39 hL
  show (BinOp.apply .sub .W64 (env.vars 39) (headS.eval env)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_sub, h39, hh, toNat_ofNat_lt hL]
  omega

end

/-! ## The column's entry of the windows' array -/

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- A word of the column's entry of the windows' array holds its entry value at a column's cut. -/
theorem Ok.colWord (hx : Ok O x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 O.fsz (x.Out O) NoH c P g st) {col : Nat} (hcol : col < O.nCols)
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ [colReg x col]))
    (hd : ∀ q ∈ c.dirty, q = (0, 0, O.fsz)) {o n v : Nat} (hon : o + n ≤ 16)
    (hw : WordAt x.m0.dmem ((colReg x col).1 + BitVec.ofNat 64 o) n v) :
    WordAt st.data.dmem ((colReg x col).1 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [add_add_ofNat]
    exact hx.envSame hA (fun _ h ↦ h) hreg (hx.colRegs_ok hcol) hd (q := colReg x col) (by simp)
      (by simp only [colReg]; omega)

/-- The windows' count. -/
theorem Ok.winLen (hx : Ok O x) : x.a.windows.length = O.nCols := by rw [hx.nCols]; exact hx.inv.2.2.2.1

/-- **The tag byte and the window's address** that the code loads at a column's cut. -/
theorem Ok.colLoads (hx : Ok O x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 O.fsz (x.Out O) NoH c P g st) {col : Nat} (hcol : col < O.nCols)
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ [colReg x col]))
    (hd : ∀ q ∈ c.dirty, q = (0, 0, O.fsz)) :
    cW.eval (c.envAt k g st.data) = decide ((winAt x.a col).2 = 0) ∧
      ((winAt x.a col).2 ≠ 0 → (c.envAt k g st.data).load 7 8 8 = (winAt x.a col).1) := by
  have hc : col < x.a.windows.length := by rw [hx.winLen]; exact hcol
  obtain ⟨htag, hadr⟩ := hx.inv.1.2.2.2.2.2.2.2.2.2.2 col hc
  have hb7 : (c.envAt k g st.data).base 7 = (colReg x col).1 := base_of hreg (r := 7) (n := 16) rfl
  have tag : (c.envAt k g st.data).load 7 0 1 =
      BitVec.ofNat 64 (if x.a.windows[col].2 = 0 then 0 else 1) := by
    apply load_of_byte
    rw [hb7]
    refine hx.colWord hA hcol hreg hd (o := 0) (by omega) ?_
    simp only [colReg, BitVec.add_zero]
    exact htag
  refine ⟨?_, fun hne ↦ ?_⟩
  · show CmpOp.apply .eq .W8 ((c.envAt k g st.data).load 7 0 1) (BitVec.ofNat 64 0) = _
    rw [tag, winAt_eq hc]
    by_cases h0 : x.a.windows[col].2 = 0
    · simp only [h0, ↓reduceIte]; decide
    · simp only [h0, ↓reduceIte, decide_false]; decide
  · rw [winAt_eq hc] at hne ⊢
    rw [load_of_wordAt (v := x.a.windows[col].1.toNat), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hb7]
    refine hx.colWord hA hcol hreg hd (o := 8) (by omega) ?_
    have := wordAt_of_usizeAt (hadr hne)
    simpa only [colReg, off, add_add_ofNat] using this

end

/-! ## A copy of the column -/

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- **A `memcpy` of the column's bytes `[n, n + len)`**, from a column's cut `A` to `B`: from the buffer's column
`c` to window `c`'s task-`t` rows. At `B` the memory facts, the windows with the bytes, the buffer. -/
theorem Ok.colMemcpy (hx : Ok O x) (hb : BufOk O) (hspec : MemcpySpec x.Sm) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH A P g st) {t c : Nat}
    (hreg : A.regions g = (x.fr O, O.fsz + 8) :: (envRegs O x ++ [colReg x c]))
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz)) (hAborn : A.born = [])
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A B 8 S (limB O) [] [] = true) (hBrs : B.rs.length ≤ 8) (hBd : B.dirty = [(0, 0, O.fsz)])
    (hB0 : (B.regions (gOf σ (A.envAt k g st.data)))[0]? = some (x.fr O, O.fsz + 8)) (hbd : B.bounds = [])
    (hal : ∀ st2 : MachineState, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (ht : x.cl.start ≤ t) (hts : t < x.cl.stop) (hcol : c < O.nCols) (hne : (winAt x.a c).2 ≠ 0) {n len : Nat}
    (hnl : n + len ≤ 8 * x.L t) (rdi : reg st1.data .rdi = dstOf x t c + BitVec.ofNat 64 n)
    (rsi : reg st1.data .rsi = srcOf O x c + BitVec.ofNat 64 n) (rdx : (reg st1.data .rdx).toNat = len)
    (rsp : rspOf st1.data = x.fr O) (hM : MemOk x st.data) (hW : WinOk x t c n st.data.dmem)
    (hBuf : BufAt st.data.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a t))
    (hP : ∀ d2 : MachineData, MemOk x d2 → WinOk x t c (n + len) d2.dmem →
      BufAt d2.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a t) →
      P' (gOf σ (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ At2 k x.m0 O.fsz (x.Out O) NoH B P' (gOf σ (A.envAt k g st.data)) st2) st1 := by
  have h0 : (A.regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  set E := A.envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  have hlen := hx.winLen
  have hc : c < x.a.windows.length := by rw [hlen]; exact hcol
  have hne' : x.a.windows[c].2 ≠ 0 := by rwa [← winAt_eq hc]
  have hfsz := hx.fsz56
  obtain ⟨hL0, hL32, hrow⟩ := hx.rows_le hts
  have hwnw := hx.win_ok hc hne'
  unfold NoWrap at hwnw
  have hDn : (dstOf x t c).toNat = x.a.windows[c].1.toNat + 256 * t := by
    rw [hx.dst_toNat hc hne' (by omega), winAt_eq hc]
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfr := hx.frame_ok
  have hbi := hb.bufIn
  -- the window's and the buffer's bytes
  have winB : ∀ j < 8 * x.L t, InRegions (fillColRegions x.kind x.a) (dstOf x t c + BitVec.ofNat 64 j) :=
    fun j hj ↦ hx.winByte hc hne' (by omega)
  have srcE : ∀ j, j < 256 → srcOf O x c + BitVec.ofNat 64 j =
      x.fr O + BitVec.ofNat 64 (O.buf + 8 + 256 * c + j) := fun j _ ↦ by
    rw [srcOf, Ctx.rsp, show (8#64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, add_add_ofNat]
    congr 2; omega
  have srcB : ∀ j < 256, scratchRet x.m0 x.S (srcOf O x c + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [srcE j hj]; exact (hx.frameByte (by omega)).1
  have srcN : (srcOf O x c).toNat = (x.fr O).toNat + (O.buf + 8 + 256 * c) := by
    have e := srcE 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e
    rw [e, hx.frameByte_toNat (by omega)]
  have frN := hx.frameByte_toNat (i := 0) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at frN
  have dN : (dstOf x t c + BitVec.ofNat 64 n).toNat = ((dstOf x t c).toNat + n) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  have sN : (srcOf O x c + BitVec.ofNat 64 n).toNat = (srcOf O x c).toNat + n := by
    rw [toNat_add_ofNat _ _ (by have := hfr.1; unfold NoWrap at this; omega)]
  have dB : ∀ j < len, dstOf x t c + BitVec.ofNat 64 n + BitVec.ofNat 64 j =
      dstOf x t c + BitVec.ofNat 64 (n + j) := fun j _ ↦ add_add_ofNat _ _ _
  have sB : ∀ j < len, srcOf O x c + BitVec.ofNat 64 n + BitVec.ofNat 64 j =
      srcOf O x c + BitVec.ofNat 64 (n + j) := fun j _ ↦ add_add_ofNat _ _ _
  have ap1 := apart_of_bytes (P := fun p ↦ ¬ scratchRet x.m0 x.S p) (n := 8 * x.L t) (n' := 256) (by omega)
    (by omega) (fun j hj ↦ (hx.win_notStk (winB j hj)).1) fun j hj h ↦ h (srcB j hj)
  have ap2 := apart_of_bytes (P := fun p ↦ ¬ scratchRet x.m0 x.S p) (b' := x.fr O) (n := 8 * x.L t) (n' := 8)
    (by omega) (by omega) (fun j hj ↦ (hx.win_notStk (winB j hj)).1) fun j hj h ↦ h (hx.frameByte (by omega)).1
  have hpre : MemcpyPre st1.data := by
    refine ⟨⟨Nat.zero_le _, by rw [rsp]; have := hfr.1; unfold NoWrap at this; omega, fun i hi ↦ ?_⟩,
      fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hk1 _ (hfr.2 i (by omega)).1
    · rw [rdx] at hj; rw [rdi, dB j hj]; exact hk1 _ (hx.jMapped (hx.winJ (winB _ (by omega))))
    · rw [rdx] at hj; rw [rsi, sB j hj]; exact hk1 _ (hx.stackMapped (srcB _ (by omega)))
    · unfold NoWrap; rw [rdi, rdx, dN, hDn]; omega
    · unfold NoWrap; rw [rsi, rdx, sN, srcN]
      have := hfr.1; unfold NoWrap at this; omega
    · unfold Apart; rw [rdi, rsi, rdx, dN, sN]; omega
    · unfold Apart; rw [rdi, rdx, rsp, dN]; omega
  -- the walk's writes: the frame below the buffer
  have hlimB : ∀ q ∈ limB O, q.1 = 0 ∧ q.2.2 ≤ O.buf + 8 := fun q hq ↦ by
    simp only [limB, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩
  have hsIn := frameWritesIn h0E hm hA.wf hlimB (callOk2_writes hok)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (fun a ↦ scratchRet x.m0 x.S a) :=
    hsIn.mono fun _ ⟨_, hi, e⟩ ↦ e ▸ (hx.frameByte (by omega)).1
  obtain ⟨hM1, hW1⟩ := hx.stackChange hM hW (hm.kept_ro hA.wf) hs1 (hm.df.trans hM.df)
  have hBuf1 := hx.bufKeep hb hBuf hsIn fun _ h ↦ h
  refine hx.memcpyCall hspec hA hm hpc hi hok (limB_ok hb) hBrs h0 hAd hAborn hBd hB0 hbd
    (fun q hq ↦ by cases hq) rsp (hm.df.trans hM.df) hpre
    (fun j hj h ↦ by
      rw [rdx] at hj; rw [rdi, dB j hj] at h
      exact (hx.win_notStk (winB _ (by omega))).2 (hx.calleeLow rsp h))
    (fun a h ↦ .inr (by
      rw [rdi, rdx] at h
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      rw [dB j hj]
      exact .inr (.inr (.inr (winB _ (by omega))))))
    hal (fun st2 hcp hso hk hsv hdf2 ↦ ?_)
  -- the copy's facts
  rw [rdi, rsi, rdx] at hcp
  rw [rdi, rdx] at hso
  have hW2 : ∀ a, (InRange (dstOf x t c + BitVec.ofNat 64 n) len a ∨ scratch st1.data x.Sm a) → WinLow O x a :=
    fun a h ↦ by
      rcases h with h | h
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
        rw [dB j hj]
        exact .inl (winB _ (by omega))
      · exact .inr (hx.calleeLow rsp h)
  refine hP _ (hx.memKeep hM1 hk hso hW2 hdf2) ?_ (hx.bufKeepW hb hBuf1 hso hW2)
  refine hx.winCopy ht hts hcol hne hnl hW1 hBuf1 hcp hso fun p hp hwp ↦ ?_
  rcases hp with h | h
  · exact h
  · exact absurd hwp fun hw ↦ (hx.win_notStk hw).2 (hx.calleeLow rsp h)

end

/-! ## The head's copy -/

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- **The head's copy**: from a column's head, its window of the height, `memcpy` of the head; at its return
(`c786`) the head's bytes in the window. -/
theorem c761_copy (hb : BufOk O) (hx : Ok O x) (hspec : MemcpySpec x.Sm)
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c761 O) (P761 O x) g st)
    {S : SState} (hm : Match ((c761 O).envAt k g st.data) S st1.data)
    (hpc : Stop.Ok ((c761 O).envAt k g st.data) k st1 (.call "memcpy" O.i786))
    (hcw : cW.eval ((c761 O).envAt k g st.data) = false) (hchk : chk761 O S = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k x.m0 O.fsz (x.Out O) NoH (c786 O) (P786 O x) g' st2 ∧
      tk g' = tk g ∧ col g' = col g) st1 := by
  obtain ⟨hR, hT, hC, hM, hW, hBuf⟩ := hA.p
  simp only [chk761, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hok⟩ := hchk
  have hcol : col g < O.nCols := hC.1
  have hreg := regions_rsC (c := c761 O) rfl hR hC.2.1
  have hd : ∀ q ∈ (c761 O).dirty, q = (0, 0, O.fsz) := fun q hq ↦ by simpa [c761, base] using hq
  have h0 : ((c761 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  set E := (c761 O).envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  obtain ⟨hcw', hwin⟩ := hx.colLoads hA hcol hreg hd
  have hne : (winAt x.a (col g)).2 ≠ 0 := by
    intro h0'; rw [hcw', decide_eq_false_iff_not] at hcw; exact hcw h0'
  have hlen := hx.winLen
  have hc : col g < x.a.windows.length := by rw [hlen]; exact hcol
  have hne' : x.a.windows[col g].2 ≠ 0 := by rwa [← winAt_eq hc]
  have hts : tk g < x.cl.stop := hT.2.1
  have hfsz := hx.fsz56
  obtain ⟨hL0, hL32, hrow⟩ := hx.rows_le hts
  have tlt := hx.task_lt hts
  have hrr : runRows = 32 := rfl
  rw [hrr] at tlt
  have hwnw := hx.win_ok hc hne'
  unfold NoWrap at hwnw
  -- the head's values
  have h25 : E.vars 25 = BitVec.ofNat 64 (tk g) := by
    show g 25 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdst : dstS.eval E = dstOf x (tk g) (col g) := by
    show BinOp.apply .add .W64 (E.load 7 8 8) (BinOp.apply .mul .W64 (t32.eval E) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hwin hne, eval_t32 h25 (by unfold tk at *; omega), ← BitVec.ofNat_mul, dstOf]
    congr 2
    omega
  set D := dstOf x (tk g) (col g) with hD
  have hDn : D.toNat = (winAt x.a (col g)).1.toNat + 256 * tk g := hx.dst_toNat hc hne' (by omega)
  rw [winAt_eq hc] at hDn
  have h39 : E.vars 39 = BitVec.ofNat 64 (8 * x.L (tk g)) := hC.2.2.2.2
  have hhead := eval_head hdst h39 (by omega)
  have hrest := eval_rest hdst h39 (by omega)
  set hd0 := min (8 * x.L (tk g)) (hOf D.toNat) with hhd0
  have hsrc : (srcS O).eval E = srcOf O x (col g) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 O.buf) (BinOp.apply .add .W64 ((Sym.ptr 0 8).eval E)
      ((Sym.bin .shl .W64 (.var 35) (.lit 8)).eval E)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, eval_ptr h0E, eval_shl _ (by decide)]
    show BitVec.ofNat 64 O.buf + (x.fr O + BitVec.ofNat 64 8 + BitVec.ofNat 64 (2 ^ 8 * (g 35).toNat)) = _
    rw [srcOf, Ctx.rsp, show (8#64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, add_add_ofNat, BitVec.add_comm,
      add_add_ofNat]
    congr 2
    unfold col
    omega
  -- the registers at the call
  have rdi : reg st1.data .rdi = D + BitVec.ofNat 64 0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hdi, hdst, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have rsi : reg st1.data .rsi = srcOf O x (col g) + BitVec.ofNat 64 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hsi, hsrc, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  have rdx : (reg st1.data .rdx).toNat = hd0 := by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hdx, hhead]
  have rsp : rspOf st1.data = x.fr O := by
    show reg st1.data .rsp = _
    rw [show reg st1.data .rsp = _ from hm.regs .rsp _ hsp, show (0 : Int) = ((0 : Nat) : Int) from rfl,
      eval_ptr h0E, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hh64 : hd0 ≤ 8 * x.L (tk g) := Nat.min_le_left _ _
  -- the ghosts at the return
  have hg' : ∀ j, j < 40 → gOf (σH O) E j = g j := fun j hj ↦ by
    refine (gOf_var fun p hp ↦ ?_).trans rfl
    simp only [σH, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  set g' := gOf (σH O) E with hg'def
  have hR' : RegG O x g' := by
    obtain ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩ := hR
    simp (disch := decide) only [RegG, BaseG, hg']
    exact ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩
  have hT' : TaskG x g' := by simp (disch := decide) only [TaskG, hg']; exact hT
  have hC' : ColG O x g' := by simp (disch := decide) only [ColG, hg']; exact hC
  have htk : tk g' = tk g := by simp only [tk, hg' 25 (by decide)]
  have hcl : col g' = col g := by simp only [col, hg' 35 (by decide)]
  have e25 : (g' 25).toNat = tk g := htk
  have e35 : (g' 35).toNat = col g := hcl
  have h35' : g' 35 = BitVec.ofNat 64 (col g') := by rw [hg' 35 (by decide), hcl, col, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  have h36' : g' 36 = x.y.wo + BitVec.ofNat 64 (16 * col g') := by rw [hg' 36 (by decide), hcl]; exact hC.2.1
  have hreg' := regions_rsC (c := c786 O) rfl hR' h36'
  have hCp : CopyG O x g' := by
    refine ⟨hne, hwin hne, ?_, ?_, ?_, ?_⟩
    · show dstS.eval E = _; rw [hdst, e25, e35]; rfl
    · show (headS.eval E).toNat = _
      rw [hhead, e25, show (g' 41) = D from hdst]
    · show (restS.eval E).toNat = _ - (headS.eval E).toNat
      rw [hrest, hhead, e25]
    · show (srcS O).eval E = _
      rw [hsrc, e35, srcOf]
  refine (hx.colMemcpy (t := tk g) (c := col g) hb hspec hA hreg hd rfl hm hpc rfl hok (le_refl _) rfl
    (by rw [hreg']; rfl) rfl (fun st2 ↦ colCut_aliases rfl hreg' hR' h35' h36') hT.1 hts hcol hne (by omega) rdi rsi rdx rsp hM hW hBuf
    fun d2 hM2 hW2 hBuf2 ↦ ?_).mono fun st2 h ↦ ⟨_, h, htk, hcl⟩
  rw [Nat.zero_add] at hW2
  refine ⟨⟨hR', hT', hC', hM2, ?_, by rw [htk]; exact hBuf2⟩, hCp⟩
  rw [htk, hcl, show (g' 42).toNat = hd0 by show (headS.eval E).toNat = _; exact hhead]
  exact hW2

end

end

end ProverAsm.Contract.Layout.FillTramp

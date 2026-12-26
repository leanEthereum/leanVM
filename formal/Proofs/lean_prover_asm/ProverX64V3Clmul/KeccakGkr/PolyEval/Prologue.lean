module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Run
public import ProverX64V3Clmul.Shim.Spec
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Run

/-!
# `PolyEval::new`'s prologue: the pushes and `powers`

**`prologue`**: from the entry, `b0` saves the callee-saved registers in the frame and calls
`powers(&mut vec, &s, 8 n_bytes)` with the vector at offset 376 of the stack region; `powers` meets
its contract (`PowersSpec`) or stops on an allocation failure. On its return the machine is at
`b1`, `In` with the runtime in the state `powers` leaves (`LiveP`: `powers`' buffer live
for `n_bytes > 0`), RBX `out`.

`powers`' precondition comes from `PolyEvalPre`'s: its areas are `PolyEvalPre`'s, apart from the
stack the pushes write (`Area.shift`, `Area.same`).
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.Powers ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.PolyEvalNew
open ProverAsm.Statement (AtAllocFailure)

set_option Elab.async false

@[expose] public section

/-- **`powers`' contract**, for the runtime `rt` with `S` bytes of stack for `malloc`. -/
def PowersSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x, Shim.SpecOrAlloc (Kraken.Labels.label! powersSym) (PowersPre rt S σ x)
    (PowersPost rt S σ x)

/-- The live blocks after `powers`: its buffer of `192 n` bytes for `n > 0`. -/
def LiveP (σ : RtState) (m0 : MachineData) (pbuf : BitVec 64) (σc : RtState) : Prop :=
  (nOf m0 = 0 ∧ σc.live = σ.live) ∨ (0 < nOf m0 ∧ σc.live = (pbuf, 192 * nOf m0) :: σ.live)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 d : MachineData}

/-! ## The precondition's areas -/

/-- An area of the precondition, as numbers: apart from the entry's stack. -/
theorem Area.apart_toNat (P : PolyEvalPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + frameBytes) σ m0 a n) :
    (rspOf m0).toNat + 8 ≤ a.toNat ∨ a.toNat + n ≤ (rspOf m0).toNat - Tb S := by
  have ha := h.2.2.1
  have hT := P.T
  unfold Apart at ha
  rw [toNat_sub_of_le hT] at ha
  unfold Tb at hT ha ⊢
  rcases ha with ha | ha
  · left; omega
  · right; omega

/-- A byte of an area is not on the entry's stack. -/
theorem Area.not_stack (P : PolyEvalPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + frameBytes) σ m0 a n) {i : Nat} (hi : i < n) :
    ¬ scratchRet m0 (Tb S) (a + BitVec.ofNat 64 i) := by
  have ha := Area.apart_toNat P h
  have hnw := h.2.1
  have := P.T'
  unfold NoWrap at hnw
  rw [scratchRet_iff P.T P.top, toNat_add_of_lt (by omega)]
  unfold Tb frameBytes powersFrame at *
  omega

/-- An area's bytes keep their values where only the stack region changed. -/
theorem Area.same (P : PolyEvalPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + frameBytes) σ m0 a n) (hs : SameOutside m0.dmem d.dmem (InRange (stkBase m0) 6592))
    {i : Nat} (hi : i < n) : d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  hs _ fun h' ↦ Area.not_stack P h hi (scratch_ret P (stack_scratch P h'))

/-- **An area for `powers`**, called from the frame. -/
theorem Area.shift (P : PolyEvalPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + frameBytes) σ m0 a n) (hk : Kept m0.dmem d.dmem) (hr : rspOf d = stkBase m0) :
    Area S σ d a n := by
  have ha := Area.apart_toNat P h
  have hT := P.T'
  have hsb := stkBase_toNat P
  refine ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, ?_, h.2.2.2⟩
  unfold Apart
  rw [hr, toNat_sub_of_le (by unfold powersFrame; omega), hsb]
  unfold Tb frameBytes powersFrame at ha
  unfold powersFrame
  omega

/-- The frame's bytes from offset `o` are apart from an area. -/
theorem Area.apart_fw (P : PolyEvalPre rt S σ s m0) {a : BitVec 64} {n : Nat}
    (h : Area (S + frameBytes) σ m0 a n) {o len : Nat} (ho : o + len ≤ 6600) (hl : 0 < len) :
    Apart (fw m0 o) len a n := by
  have ha := Area.apart_toNat P h
  have hT := P.T'
  unfold Apart
  rw [fw_toNat P (by omega)]
  unfold Tb frameBytes powersFrame at ha
  omega

end

/-! ## `b0` and the call -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 : MachineData}

omit [Host] in
theorem shl3_eval (x : BitVec 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x.toNat) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem stk8 : stkBase m0 + 8#64 = spOf m0 := by
  unfold stkBase spOf
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **`powers`' return**: `In` at `b1`. -/
theorem after_powers (P : PolyEvalPre rt S σ s m0) {d1 : MachineData}
    {ret : BitVec 64} (hm1 : Match (fEnv m0 m0 ret) p0.out d1)
    (hso1 : SameOutside m0.dmem d1.dmem (InRange (stkBase m0) 6592)) (hk1 : Kept m0.dmem d1.dmem)
    (hrsp1 : rspOf d1 = stkBase m0) (hrdi1 : reg d1 .rdi = fw m0 376)
    (hrdx1 : reg d1 .rdx = BitVec.ofNat 64 (8 * nOf m0)) (hrbx1 : reg d1 .rbx = reg m0 .rdi)
    (hdx8 : (reg d1 .rdx).toNat = 8 * nOf m0) (hpre : PowersPre rt S σ s d1) {st2 : MachineState}
    (hpost : PowersPost rt S σ s d1 st2.data) (hpc2 : st2.pc = Host.addrOf (k + b1Offset))
    (hrsp2 : rspOf st2.data = rspOf d1 + 8#64) {R : MachineState → Prop}
    (cont : ∀ st σc pbuf, st.pc = Host.addrOf (k + b1Offset) → In rt S σ s m0 pbuf σc st.data →
      LiveP σ m0 pbuf σc → reg st.data .rbx = reg m0 .rdi → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st2 := by
  have hT := P.T'
  have htop := P.top
  have hsb := stkBase_toNat P
  have hsv := hpost.1
  have hdf2 := hpost.2.1
  obtain ⟨σ1, pbuf, hf12, h0, h8, h16, hel, hlv⟩ := powers_frame hpre hpost
  rw [hrdi1] at hf12 h0 h8 h16
  rw [hrdx1] at h0 h16
  rw [hdx8] at hel hlv
  simp only [fw_add] at h8 h16
  have hrS : S + powersFrame ≤ (rspOf d1).toNat := by rw [hrsp1, hsb]; unfold powersFrame; omega
  -- The frame from the entry to `powers`' entry.
  have f01 : Frame rt σ σ (InRange (stkBase m0) 6592) (fun _ ↦ False) m0 d1 :=
    Frame.of_writes P.rt hk1 hso1 fun p hp ↦ scratch_ret P (stack_scratch P hp)
  have hfr : Fr rt S σ m0 σ1 st2.data := by
    refine (f01.trans hf12).mono (fun p hp ↦ ?_) fun _ h ↦ h.elim id id
    rcases hp with hp | hp | hp | hp
    · exact .inl (stack_scratch P hp)
    · refine .inl ?_
      rw [scratch_iff hrS, hrsp1, hsb] at hp
      rw [scratch_iff P.T]
      unfold Tb frameBytes powersFrame at *
      omega
    · refine .inl ?_
      rw [inRange_num (fw_toNat P (by omega)) (by omega)] at hp
      rw [scratch_iff P.T]
      unfold Tb frameBytes powersFrame
      omega
    · refine .inr (.inr ?_)
      rcases hp with h | h
      · exact .inl h
      · exact .inr (isNone_of_kept hk1 h)
  -- The frame's bytes but `powers`' vector are not `powers`' writes.
  have hnw : ∀ o, o < 6600 → (o < 376 ∨ 400 ≤ o) →
      ¬ σ.own (fw m0 o) ∧ ¬ (scratch d1 (S + powersFrame) (fw m0 o) ∨
        InRange (fw m0 376) 24 (fw m0 o) ∨ Fresh σ d1 (fw m0 o)) := by
    intro o ho ho'
    have hown : ¬ σ.own (fw m0 o) := P.rt.2.2.2.1 _ (fw_scratchRet P ho)
    refine ⟨hown, ?_⟩
    rintro (h | h | h | h)
    · rw [scratch_iff hrS, hrsp1, hsb, fw_toNat P ho] at h
      omega
    · exact fw_notin P (by decide) (by decide) ho (by omega) h
    · exact hown h
    · exact not_isNone_of_isSome (fw_mapped P (fun p _ ↦ hk1 p) ho) h
  have hfresh : ∀ p, Fresh σ d1 p → Fresh σ m0 p := fun p h ↦
    h.elim .inl fun h ↦ .inr (isNone_of_kept hk1 h)
  have I : In rt S σ s m0 pbuf σ1 st2.data := by
    refine ⟨by rw [hrsp2, hrsp1, stk8], hdf2, hfr, fun q hq ↦ ?_, h0, h8, h16, hel, fun hn ↦ ?_,
      fun hn ↦ ?_⟩
    · have hq' := savedAt_off q hq
      refine keep_word hf12 (word_write hm1 (by omega) (p0_find q hq)) fun i hi ↦ ?_
      rw [fw_add]
      exact hnw _ (by omega) (by omega)
    · rcases hlv with ⟨h, -⟩ | ⟨-, hl, -⟩
      · omega
      · rw [hl, show 24 * (8 * nOf m0) = 192 * nOf m0 by ring]
        exact List.mem_cons_self
    · rcases hlv with ⟨h, -⟩ | ⟨-, -, hf⟩
      · omega
      · exact fun i hi ↦ hfresh _ (hf i (by omega))
  refine cont st2 σ1 pbuf hpc2 I ?_ (by rw [← hrbx1]; exact hsv.regs .rbx rfl)
  rcases hlv with ⟨h, -, hl⟩ | ⟨h, hl, -⟩
  · exact .inl ⟨by omega, hl⟩
  · exact .inr ⟨by omega, by rw [hl, show 24 * (8 * nOf m0) = 192 * nOf m0 by ring]⟩

/-- **The prologue**: `b0`, then `powers`; at `b1` the machine is `In`, RBX `out`. -/
theorem prologue (hp : Placed code k) (hdk : DfKept) (hpow : PowersSpec rt S)
    (P : PolyEvalPre rt S σ s m0) {R : MachineState → Prop} (hstop : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ st σc pbuf, st.pc = Host.addrOf (k + b1Offset) → In rt S σ s m0 pbuf σc st.data →
      LiveP σ m0 pbuf σc → reg st.data .rbx = reg m0 .rdi → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Kraken.Labels.label! entryLabel⟩ := by
  rw [hp.label entry_at, entry_eq]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hT := P.T'
  have htop := P.top
  have hsb := stkBase_toNat P
  have hwf := fEnv_wf (d := m0) (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec) P
    (fun _ _ h ↦ h)
  have hm0 : Match (fEnv m0 m0 (Host.addrOf (k + b0Offset + b0.length)).toBitVec) eS m0 :=
    match_baseS (o := 6592) (by decide) (by simp) P.gotBytes
  refine df_then hdk (exec_then (R := fun st ↦
      Match (fEnv m0 m0 (Host.addrOf (k + b0Offset + b0.length)).toBitVec) p0.out st.data ∧
      PcOk (fEnv m0 m0 (Host.addrOf (k + b0Offset + b0.length)).toBitVec) p0.exit
        (Host.addrOf (k + b0Offset + b0.length)) st) hk0 p0.run hwf (fun _ _ ↦ rfl) hm0
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [p0_exit] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  obtain ⟨hr_sp, hr_di, hr_si, hr_dx, hr_bx, -⟩ := p0_regs
  -- The state at `powers`' entry.
  have hso1 : SameOutside m0.dmem st1.data.dmem (InRange (stkBase m0) 6592) :=
    same_stack hm1 hwf p0_writes
  have hk1 : Kept m0.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = stkBase m0 := by
    have := hm1.regs .rsp _ hr_sp
    simp [Sym.eval, Env.base, regsOf] at this
    exact this
  have hrdi1 : reg st1.data .rdi = fw m0 376 := by
    have := hm1.regs .rdi _ hr_di
    simp [Sym.eval, Env.base, regsOf] at this
    exact this
  have hrsi1 : reg st1.data .rsi = reg m0 .rsi := hm1.regs .rsi _ hr_si
  have hn8 : (reg m0 .rdx).toNat < 2 ^ 50 := P.n
  have hn8' : nOf m0 < 2 ^ 50 := P.n
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 (8 * nOf m0) := by
    show st1.data.regs.get64 .rdx = _
    rw [hm1.regs .rdx _ hr_dx]
    exact shl3_eval _
  have hrbx1 : reg st1.data .rbx = reg m0 .rdi := hm1.regs .rbx _ hr_bx
  have hdx8 : (reg st1.data .rdx).toNat = 8 * nOf m0 := by
    rw [hrdx1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hpre : PowersPre rt S σ s st1.data := by
    have hst : ∀ i < 24, scratchRet m0 (Tb S) (fw m0 376 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [fw_add]; exact fw_scratchRet P (by omega)
    have hrt : RtPre rt (S + powersFrame + 6592) σ m0 := by
      rw [show S + powersFrame + 6592 = S + frameBytes + powersFrame by
        unfold frameBytes powersFrame; omega]
      exact P.rt
    refine ⟨RtPre.of_push hrt (by rw [hrsp1]; rfl) hk1 hso1, by rw [hdf1]; exact P.df,
      by rw [hrsp1, hsb]; have := P.rsp16; omega, by rw [hdx8]; omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.spill16, ?_, ?_, ?_⟩
    · rw [hrdi1]
      refine ⟨fun i hi ↦ by rw [fw_add]; exact fw_mapped P (fun p _ ↦ hk1 p) (by omega),
        by unfold NoWrap; rw [fw_toNat P (by omega)]; omega, ?_,
        fun i hi ↦ P.rt.2.2.2.1 _ (hst i hi)⟩
      unfold Apart
      rw [hrsp1, toNat_sub_of_le (by rw [hsb]; unfold powersFrame; omega), hsb,
        fw_toNat P (by omega)]
      unfold powersFrame
      omega
    · rw [hrdi1]
      intro l hl i hi h
      refine P.rt.2.2.2.2.2 l hl i hi ?_
      rw [inRange_num (fw_toNat P (by omega)) (by omega)] at h
      rw [scratchRet_iff P.T P.top]
      unfold Tb frameBytes powersFrame
      omega
    · rw [hrsi1]; exact Area.shift P P.xp hk1 hrsp1
    · rw [hrsi1]; exact F192At.of_same hso1 P.x fun i hi h ↦
        Area.not_stack P P.xp hi (scratch_ret P (stack_scratch P h))
    · exact Area.shift P P.one hk1 hrsp1
    · exact BytesAt.of_same P.oneBytes fun i hi ↦ Area.same P P.one hso1 (by simpa using hi)
    · exact Area.shift P P.spill hk1 hrsp1
    · exact BytesAt.of_same P.spillBytes fun i hi ↦
        Area.same P P.spill hso1 (by simpa [spillBytes] using hi)
    · rw [hrdi1, hrsi1]; exact Area.apart_fw P P.xp (by omega) (by omega)
    · rw [hrdi1]; exact Area.apart_fw P P.one (by omega) (by omega)
    · rw [hrdi1]; exact Area.apart_fw P P.spill (by omega) (by omega)
  -- `powers`.
  have hpc1' : st1.pc = Kraken.Labels.label! powersSym := hpc1
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1' hm1 hdf1 hret1 hso1 hk1 hrsp1 hrdi1 hrsi1 hrdx1 hrbx1 hdx8 hpre
  subst hpc1'
  refine Eventually.bind (hpow σ s d1 hpre) fun st2 h ↦ ?_
  rcases h with ⟨hpc2, hrsp2, hpost⟩ | hst
  · exact after_powers P hm1 hso1 hk1 hrsp1 hrdi1 hrdx1 hrbx1 hdx8 hpre hpost
      (by rw [hpc2, hret1, Nat.add_assoc, b0_next]) hrsp2 cont
  · exact .done _ (hstop _ hst)

end

end ProverX64V3Clmul.KeccakGkr.PolyEval

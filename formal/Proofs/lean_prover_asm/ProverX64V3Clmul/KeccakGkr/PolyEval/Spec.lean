module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Loop
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Loop
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Field.Powers

/-!
# `PolyEval::new` on x86-64

**`polyEval_spec`**: rustc's `basis::PolyEval::new`, placed anywhere in the program, meets its
contract (`PolyEvalPre`, `PolyEvalPost`) or stops on an allocation failure, given the contracts of
the functions it calls: `powers` (`PowersSpec`), `malloc`, `memset`, `memmove` and `free`.
**`polyEval_spec_placed`**: the same with `powers` placed in the program, its contract by
`powers_spec`.

The run: `prologue` (`b0`, `powers`), `from_b1` (the size check, the allocation), `loop` (the
chunks), then `epilogue` here: `b19` writes the `Vec` at `out`; for `n_bytes = 0` `b21` returns,
else `b20` restores the registers and tail-calls `free` on `powers`' buffer.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.Powers ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.PolyEvalNew
open ProverAsm.Statement (AtAllocFailure)

set_option Elab.async false

@[expose] public section

/-- The run's end: `PolyEval::new`'s return with its postcondition, or an allocation
failure. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ PolyEvalPost rt S σ s m0 st.data) ∨
    AtAllocFailure st

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc : RtState} {s : F192} {m0 d d' : MachineData}

omit [Kraken.Labels] in
theorem savedAt_cover : ∀ r, calleeSaved r = true → ∃ o, (r, o) ∈ savedAt := by
  intro r hr
  cases r <;> simp_all [calleeSaved, savedAt]

omit [Kraken.Labels] in
theorem fw6600 : fw m0 6600 = rspOf m0 + 8#64 := by
  unfold fw stkBase
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem fw6592 : fw m0 6592 = rspOf m0 := by
  unfold fw stkBase
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The registers a block restores** from their slots: the entry's callee-saved registers. -/
theorem saved_of_loads {ret : BitVec 64} {S' : SState} (hm : Match (fEnv m0 d ret) S' d')
    (hs : ∀ q ∈ savedAt, S'.reg q.1 = some (.load 0 q.2 8))
    (hw : ∀ q ∈ savedAt, KeccakF.WordAt d.dmem (fw m0 q.2) (reg m0 q.1)) :
    ∀ r, calleeSaved r = true → d'.regs.get64 r = m0.regs.get64 r := by
  intro r hr
  obtain ⟨o, ho⟩ := savedAt_cover r hr
  rw [hm.regs r _ (hs _ ho)]
  exact word_load (hw _ ho)

/-- A byte the step neither writes, nor gives the runtime, nor finds the runtime's keeps its
value. -/
theorem keep_word' {σc' : RtState} {W' G' : BitVec 64 → Prop} (hf : Frame rt σc σc' W' G' d d')
    {a v : BitVec 64} (hb : KeccakF.WordAt d.dmem a v)
    (h : ∀ i < 8, ¬ σc.own (a + BitVec.ofNat 64 i) ∧ ¬ W' (a + BitVec.ofNat 64 i) ∧
      ¬ G' (a + BitVec.ofNat 64 i)) : KeccakF.WordAt d'.dmem a v :=
  BytesAt.of_same hb fun i hi ↦ by
    have hi' : i < 8 := by simpa using hi
    exact Frame.get_eq hf (h i hi').1 (h i hi').2.1 (h i hi').2.2 (by rw [hb i hi]; rfl)

theorem keep_f192' {σc' : RtState} {W' G' : BitVec 64 → Prop} (hf : Frame rt σc σc' W' G' d d')
    {a : BitVec 64} {e : F192} (he : F192At d.dmem a e)
    (h : ∀ i < 24, ¬ σc.own (a + BitVec.ofNat 64 i) ∧ ¬ W' (a + BitVec.ofNat 64 i) ∧
      ¬ G' (a + BitVec.ofNat 64 i)) : F192At d'.dmem a e := by
  refine ⟨keep_word' hf he.1 fun i hi ↦ h i (by omega), keep_word' hf he.2.1 fun i hi ↦ ?_,
    keep_word' hf he.2.2 fun i hi ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add']
    exact h _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add']
    exact h _ (by omega)

end

/-! ## The end -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 : MachineData}

/-- **The end** (`b19`): the `Vec` at `out`, then the return (`b21`, `n_bytes = 0`) or `free` of
`powers`' buffer by a tail call (`b20`). -/
theorem epilogue (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S)
    (P : PolyEvalPre rt S σ s m0) {pbuf : BitVec 64} {σc : RtState} {buf cap : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b19Offset))
    (E : Ed rt S σ s m0 pbuf σc buf cap st.data) :
    Eventually (step1 Host.exe) (Done rt S σ s m0) st := by
  have hT := P.T'
  have htop := P.top
  have hn8 : nOf m0 < 2 ^ 50 := P.n
  have I := E.I
  have hk19 : b19.IsInfixAt Host.prog (k + b19Offset) := b19_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := oEnv_wf P I.fr.1
  have hm0 : Match (oEnv m0 st.data) oS st.data := match_oS I.rsp (I.fr.got P) E.w152
  have hout := P.out
  have hnwo : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hout.2.1
  -- `out`'s bytes: not on the stack, not `Fresh`, not the runtime's.
  have hout_fresh : ∀ {p}, InRange (reg m0 .rdi) 24 p → ¬ Fresh σ m0 p :=
    fun h ↦ not_fresh_area hout h
  have hout_stack : ∀ {p}, InRange (reg m0 .rdi) 24 p → ¬ scratchRet m0 (Tb S) p := fun h ↦ by
    have hi : (_ - reg m0 .rdi).toNat < 24 := h
    rw [inRange_eq h]
    exact Area.not_stack P hout hi
  refine df_then hdk (exec_at (R := fun st' ↦ Match (oEnv m0 st.data) p19.out st'.data ∧
      PcOk (oEnv m0 st.data) p19.exit (Host.addrOf (k + b19Offset + b19.length)) st') hk19 p19.run
    hwf (fun _ h ↦ by rw [p19_exit] at h; cases h) hpc hm0 fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [p19_exit] at hpc1
  have hb5 : (oEnv m0 st.data).regions[5]? = some (reg m0 .rdi, 24) := rfl
  have hb0 : (oEnv m0 st.data).regions[0]? = some (stkBase m0, stackBytes) := rfl
  have hl24 : (oEnv m0 st.data).load 0 24 8 = buf := KeccakF.load_of_wordAt E.w24
  have hl32 : (oEnv m0 st.data).load 0 32 8 = cap := KeccakF.load_of_wordAt E.w32
  have hl376 : (oEnv m0 st.data).load 0 376 8 = BitVec.ofNat 64 (8 * nOf m0) :=
    KeccakF.load_of_wordAt I.pcap
  have w0 : KeccakF.WordAt st1.data.dmem (reg m0 .rdi) cap := by
    have := hm1.bytesAt_write hb5 (o := 0) (n := 8) (v := .load 0 32 8) (by omega)
      (by rw [p19_mem]; decide)
    rw [show (Sym.load 0 32 8).eval (oEnv m0 st.data) = cap from hl32,
      show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi by simp] at this
    exact this
  have w8 : KeccakF.WordAt st1.data.dmem (reg m0 .rdi + 8#64) buf := by
    have := hm1.bytesAt_write hb5 (o := 8) (n := 8) (v := .load 0 24 8) (by omega)
      (by rw [p19_mem]; decide)
    rwa [show (Sym.load 0 24 8).eval (oEnv m0 st.data) = buf from hl24] at this
  have w16 : KeccakF.WordAt st1.data.dmem (reg m0 .rdi + 16#64) (reg m0 .rdx) := by
    have := hm1.bytesAt_write hb5 (o := 16) (n := 8) (v := .reg .r14) (by omega)
      (by rw [p19_mem]; decide)
    rwa [show (Sym.reg .r14).eval (oEnv m0 st.data) = reg m0 .rdx from E.r14] at this
  -- The `Vec`'s writes: `out` only.
  have hso : SameOutside st.data.dmem st1.data.dmem (InRange (reg m0 .rdi) 24) := by
    intro a ha
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ha ?_
    have hr : w.r = 5 ∧ w.off + w.n ≤ 24 := by
      rw [p19_mem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
    rw [hr.1, hb5] at hb
    cases hb
    rw [Runtime.inRange_iff hnwo]
    omega
  have hfo : Frame rt σc σc (InRange (reg m0 .rdi) 24) (fun _ ↦ False) st.data st1.data :=
    Frame.of_same I.fr.rtAt (hm1.kept hwf) hso (fun p hp' ho ↦ hout_fresh hp' (Frame.own_fresh I.fr ho))
      fun l hl i hi hp' ↦ P.outGot l hl i hi hp'
  have hnotfw : ∀ {p : BitVec 64} {a n : Nat}, a + n ≤ 6600 → ¬ scratchRet m0 (Tb S) p →
      ¬ InRange (fw m0 a) n p := fun ha hp' h ↦ by
    have hi : (_ - fw m0 _).toNat < _ := h
    rw [inRange_eq h, fw_add] at hp'
    exact hp' (fw_scratchRet P (by omega))
  have hnotpbuf : ∀ {p : BitVec 64}, ¬ Fresh σ m0 p → ¬ InRange pbuf (192 * nOf m0) p :=
    fun hp' h ↦ by
      have hn : 0 < nOf m0 := by
        rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
        · unfold InRange at h; rw [h0] at h; omega
        · exact h0
      rw [inRange_eq h] at hp'
      exact hp' (I.pfresh hn _ h)
  have hrsp1 : rspOf st1.data = spOf m0 := by
    rw [spOf_eq, ← stk_ofInt 8]; exact hm1.regs .rsp _ p19_regs
  have I1 : In rt S σ s m0 pbuf σc st1.data :=
    I.step P hfo (fun p hp' ↦ ⟨.inr (.inl hp'), hnotfw (by decide) (hout_stack hp'),
      hnotfw (by decide) (hout_stack hp'), hnotpbuf (hout_fresh hp')⟩) hrsp1 (hdf1.trans I.df)
      I.plive
  have htabs1 : Tabs s m0 buf (nOf m0) st1.data.dmem := by
    rcases E.live with ⟨hn, -⟩ | ⟨-, -, hb⟩
    · intro k hk; omega
    · exact Tabs.keep I.fr hb hfo le_rfl (fun p hp' hin ↦ hout_fresh hp' (by
        have hi : (p - buf).toNat < _ := hin
        rw [inRange_eq hin]; exact hb.2 _ hi)) E.tabs
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hpc1
  rw [hl376] at hpc1
  rcases E.live with ⟨hn, hcap, hbuf, hl⟩ | ⟨hn, hcap, hb⟩
  · -- `n_bytes = 0`: the return (`b21`).
    rw [hn] at hpc1
    simp only [Nat.mul_zero, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_20_at, label_20_eq] at hpc1
    have hk21 : b21.IsInfixAt Host.prog (k + b21Offset) := b21_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine I1.run hdk P hpc1 hk21 p21.run (ret := 0) (fun _ h ↦ by rw [p21_exit] at h; cases h)
      fun st2 hm2 hpc2 hdf2 ↦ .done _ (.inl ?_)
    rw [p21_exit] at hpc2
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq (fEnv_wf P I1.fr.1) p21_mem
    have hst : StackOk m0 6592 := StackOk.mono P.rt.1 (by unfold frameBytes powersFrame; omega)
    refine ⟨?_, ?_, ⟨fun r hr ↦ saved_of_loads hm2 p21_regs.2 I1.saved r hr,
      fun p hp' ↦ by rw [hd2]; exact I1.fr.1 p fun h ↦ h.elim hp' id⟩, hdf2, σc, cap, buf,
      hd2 ▸ w0, hd2 ▸ w8, hd2 ▸ w16, fun k hk ↦ by unfold nOf at hn; omega, ?_,
      .inl ⟨hn, hcap, hbuf, hl⟩⟩
    · rw [hpc2]
      exact ProverX64V3Clmul.Calib.load_ret (F := 6592) (rest := (regsOf m0).tail) hst
        (Fr.ret P I1.fr)
    · exact (reg_fw (o := 6600) hm2 p21_regs.1).trans fw6600
    · refine Frame.drop_w ((I1.fr.congr hd2).mono (fun p h ↦ ?_) fun _ h ↦ h) fun _ h ↦ h
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
  · -- `n_bytes > 0`: `free` of `powers`' buffer by a tail call (`b20`).
    have hne0 : (BitVec.ofNat 64 (8 * nOf m0) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    rw [hne0] at hpc1
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
    have hk20 : b20.IsInfixAt Host.prog (k + b20Offset) := b20_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine I1.run hdk P (by rw [hpc1, Nat.add_assoc, b19_next]) hk20 p20.run (ret := 0)
      (fun _ h ↦ by rw [p20_exit] at h; cases h) fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [p20_exit] at hpc2
    obtain ⟨hr_sp, hr_di, hr_sv⟩ := p20_regs
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq (fEnv_wf P I1.fr.1) p20_mem
    have hrsp2 : rspOf st2.data = rspOf m0 := (reg_fw (o := 6592) hm2 hr_sp).trans fw6592
    have hrdi2 : reg st2.data .rdi = pbuf := (hm2.regs .rdi _ hr_di).trans (word_load I1.pptr)
    have hsv2 := saved_of_loads hm2 hr_sv I1.saved
    have hf2 : Fr rt S σ m0 σc st2.data := I1.fr.congr hd2
    have hpre : RtPre rt S σc st2.data :=
      RtPre.of_frame P.rt hf2 hrsp2 (by unfold frameBytes powersFrame; omega) fun _ h ↦ h.elim
    have hlivep := I1.plive hn
    have hlive : (buf, 6144 * nOf m0) ∈ σc.live := by rw [hb.1]; exact List.mem_cons_self
    refine free_call_off (n := 192 * nOf m0) hfree hpc2 hpre hdf2 (by rw [hrdi2]; exact hlivep)
      (fun i hi h ↦ not_fresh_stack P (p := pbuf + BitVec.ofNat 64 i) (by
        rw [hrdi2, scratchRet_iff (by rw [hrsp2]; have := P.T; unfold Tb frameBytes powersFrame at this; omega)
          (by rw [hrsp2]; exact P.top), hrsp2] at h
        rw [scratchRet_iff P.T P.top]
        unfold Tb frameBytes powersFrame
        omega) (I1.pfresh hn i hi))
      fun st3 σ' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 _ ↦ .done _ (.inl ?_)
    rw [hrdi2] at hf3 hl3
    -- A byte of `free`'s scratch stack is on the entry's.
    have hscr0 : ∀ {q}, scratch st2.data S q → scratch m0 (Tb S) q := fun h ↦ by
      rw [scratch_iff (by rw [hrsp2]; omega), hrsp2] at h
      rw [scratch_iff P.T]
      unfold Tb frameBytes powersFrame
      omega
    have hscr : ∀ {q}, scratch st2.data S q → scratchRet m0 (Tb S) q := fun h ↦
      scratch_ret P (hscr0 h)
    have hkout : ∀ {a v}, (∀ i < 8, InRange (reg m0 .rdi) 24 (a + BitVec.ofNat 64 i)) →
        KeccakF.WordAt st1.data.dmem a v → KeccakF.WordAt st3.data.dmem a v := fun hin hw ↦
      keep_word' hf3 (hd2 ▸ hw) fun i hi ↦ ⟨fun ho ↦ hout_fresh (hin i hi) (Frame.own_fresh I1.fr ho),
        fun h ↦ hout_stack (hin i hi) (hscr h), hnotpbuf (hout_fresh (hin i hi))⟩
    have hin : ∀ o, o + 8 ≤ 24 → ∀ i < 8,
        InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o ho i hi ↦ by rw [add_ofNat_add']; exact inRange_add (by omega) (by omega)
    have hne : (buf, 6144 * nOf m0) ≠ (pbuf, 192 * nOf m0) := fun h ↦ by
      have := congrArg Prod.snd h
      simp only at this
      omega
    have hfin : Frame rt σ σ' (fun p ↦ scratch m0 (Tb S) p ∨ InRange (reg m0 .rdi) 24 p) (fun _ ↦ False) m0 st3.data := by
      refine Frame.drop_w (W' := Fresh σ m0) (Frame.drop_g (((hf2.trans hf3).mono (fun p h ↦ ?_)
        fun _ h ↦ h)) ?_) fun _ h ↦ h
      · rcases h with (h | h | h) | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h
        · exact .inl (.inl (hscr0 h))
      · intro p h
        rcases h with h | h
        · exact h.elim
        · have hi : (p - pbuf).toNat < _ := h
          rw [inRange_eq h]
          exact I1.pfresh hn _ hi
    refine ⟨by rw [hpc3]; exact retOf_congr hrsp2 fun j hj ↦ by rw [hd2]; exact Fr.ret P I1.fr j hj,
      by rw [hrsp3, hrsp2], ⟨fun r hr ↦ (hsv3 r hr).trans (hsv2 r hr),
        fun p hp' ↦ hfin.1 p fun h ↦ h.elim hp' id⟩, hdf3, σ', cap, buf,
      hkout (fun i hi ↦ by simpa using hin 0 (by omega) i hi) w0, hkout (hin 8 (by omega)) w8,
      hkout (hin 16 (by omega)) w16, fun k hk b hb' ↦ ?_, ?_, .inr ⟨hn, hcap, ?_⟩⟩
    · obtain ⟨e, he, hv⟩ := htabs1 k hk b hb'
      refine ⟨e, keep_f192' hf3 (hd2 ▸ he) fun i hi ↦ ?_, hv⟩
      have hq := tab_byte (buf := buf) (c := nOf m0) (k := k) (b := b) (i := i)
        (by have := (I1.fr.2.2.1.2.2 _ hlive).2.2.2; simp only at this; omega) hk hb' hi
      have hfr := hb.2 _ (by have : _ := hq; exact this)
      refine ⟨(Frame.live_off I1.fr hlive hq).1, fun h ↦ ?_, hb.not_pbuf I1.fr hn hq⟩
      rw [inRange_eq hq] at h
      exact not_fresh_stack P (hscr h) (hb.2 _ hq)
    · exact hfin
    · rw [hl3, hb.1, List.erase_cons_tail (by simpa using hne), List.erase_cons_head]

/-- **`PolyEval::new` meets its contract** or stops on an allocation failure, given its
callees'. -/
theorem polyEval_spec (hp : Placed code k) (hdk : DfKept) (hpow : PowersSpec rt S)
    (hmal : MallocSpec rt S) (hset : MemsetSpec S) (hmove : MemmoveSpec S) (hfree : FreeSpec rt S)
    (σ : RtState) (s : F192) :
    Shim.SpecOrAlloc (Kraken.Labels.label! entryLabel) (PolyEvalPre rt S σ s)
      (PolyEvalPost rt S σ s) := by
  intro m0 P
  have hstop : ∀ st, AtAllocFailure st → Done rt S σ s m0 st := fun _ h ↦ .inr h
  refine prologue hp hdk hpow P hstop fun st σ1 pbuf hpc I hL hrbx ↦ ?_
  exact from_b1 hp hdk hmal P hpc I hL hrbx hstop
    (fun st σc buf hpc A ↦ loop hp hdk hset hmove P (fun st hpc E ↦ epilogue hp hdk hfree P hpc E)
      _ 0 st rfl hpc A)
    fun st σc buf cap hpc E ↦ epilogue hp hdk hfree P hpc E

/-- **`PolyEval::new` meets its contract** or stops on an allocation failure, with `powers`
placed in the program. -/
theorem polyEval_spec_placed (hp : Placed code k) {kp : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) (hdk : DfKept) (hmal : MallocSpec rt S)
    (hset : MemsetSpec S) (hmove : MemmoveSpec S) (hfree : FreeSpec rt S) (σ : RtState) (s : F192) :
    Shim.SpecOrAlloc (Kraken.Labels.label! entryLabel) (PolyEvalPre rt S σ s)
      (PolyEvalPost rt S σ s) :=
  polyEval_spec hp hdk (fun σ x ↦ powers_spec hpp hmal σ x) hmal hset hmove hfree σ s

end

end ProverX64V3Clmul.KeccakGkr.PolyEval

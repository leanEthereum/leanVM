module

public import NativeRustcX64.XmssVerify.Codeword.Loop

/-!
# Region 3: the codeword

From `b11` with the message digest at `1776` (`Run.AtCodeword`): `b11` tests whether the digest is
a codeword (`eval_cwCond` of its words `loW`, `hiW`) and returns 0 through `b51` if not; else
`b12` starts the loop with the digest's words in RDX and RSI, the loop `b13` stores the 64 digits
at `1680` (`loop_run`), and `b14` sets the chains' registers, R13 at `128`, and jumps to `b17`
with `Run.AtChains` of the codeword (`codeword_spec : CodewordSpec`).
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify Codeword

namespace Codeword

public section

/-- The message digest is 16 bytes. -/
theorem length_digest (r : Run) : r.digest.length = 16 := by
  rw [Run.digest, messageDigest, Keccak.hashBytes, take16_digestBytes,
    Native.Keccak.Proof.length_wordsBytes]
  rfl

/-- The digest's two words, loaded from `1776`. -/
theorem load_digest (r : Run) [Labels] {m : MachineData}
    (hD : BytesAt m.dmem (r.off 1776) r.digest) :
    (r.env m (fun _ ↦ 0) 0).load 0 1776 8 = loW r.digest ∧
      (r.env m (fun _ ↦ 0) 0).load 0 1784 8 = hiW r.digest := by
  have hl := BytesAt.slice hD 0 8
  have hh := BytesAt.slice hD 8 8
  rw [List.drop_zero, Run.off, addr_add_add] at hl
  rw [Run.off, addr_add_add] at hh
  exact ⟨Env.load_of_bytesAt (by simp [length_digest r]) hl,
    Env.load_of_bytesAt (by simp [length_digest r]) hh⟩

variable [Host]

/-- **`b14`**: from the loop's end, the chains' registers, the leaf index at `128`, and the jump
to `b17`, with the digits `x` at `1680`. -/
theorem b14_spec (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {x : List UInt8} (hx64 : x.length = 64) {m : MachineData} (hF : r.Frame m)
    (hI : r.Inputs m) (hD : BytesAt m.dmem (r.off 1680) x) (h13 : Run.RegIs m .r13 r.eReg)
    (hbp : Run.RegIs m .rbp (r.off 96)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b17Offset ∧ r.AtChains x st.data)
      ⟨m, r.pc b14Offset⟩ := by
  have hok := b14Ok_eq
  unfold b14Ok at hok
  rcases hx : exec b14 (Run.frameState []) with _ | ⟨S, x'⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, sdx, s15, sbx, s12, s13, sbp, ssp, hfw, c128, n0, n1⟩ := hok
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine blk r hp b14_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st hm' hpc ↦ .done _ ⟨hpc.trans (labelAt r hp b17_in_code (l := label_6) rfl), ?_⟩
  have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
    r.bytesAt_kept (m := m) (m' := st.data) hpre hm' hwf (o := o) (bs := bs) ho hb hn
  have h128 : r.WordAt st.data 128 (UInt64.ofBitVec r.eReg) :=
    frame_write_word hm' (by rw [Run.frameRegion_eq]; omega) c128 h13
  exact ⟨hx64, Run.Frame.of_match r hpre hF hm' hwf ssp hfw,
    ⟨kept (by rw [r.hpk]; omega) hI.1 (noWriteIn_mono n0 (by omega) (by rw [r.hpk]; omega)),
      kept (by rw [length_sigMem r]; omega) hI.2
        (noWriteIn_mono n1 (by omega) (by rw [length_sigMem r]; omega))⟩,
    kept (by rw [hx64]; omega) hD (noWriteIn_mono n1 (by omega) (by rw [hx64]; omega)),
    regIs_lit hm' sdx, regIs_ptr hm' s15, regIs_label hm' sbx, regIs_label hm' s12,
    regIs_reg hm' s13 h13, h128, regIs_reg hm' sbp hbp⟩

end

end Codeword

public section

variable [Host]

/-- **Region 3, the codeword** (`CodewordSpec`): from `b11` with the message digest at `1776`,
the machine returns 0 if the digest is not a codeword, else reaches the chains at `b17` with its
digits at `1680`. -/
theorem codeword_spec : CodewordSpec := by
  intro r hp _ hpre m hA
  obtain ⟨hF, hI, hD, h13, hbp⟩ := hA
  have ⟨hlo, hhi⟩ := load_digest r hD
  have hV := leNat_words (length_digest r)
  have hok := headOk_eq
  unfold headOk at hok
  rcases hx : exec b11 (Run.frameState []) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  dsimp only at hok
  rcases hx2 : exec b12 S with _ | ⟨S2, x2⟩
  · rw [hx2] at hok
    simp at hok
  rw [hx2] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, ssp, hfw, rfl, smem, ssp2, sdx, ssi, sax, sdi, s13, sbp⟩ := hok
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine blk r hp b11_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  -- `b11`: the test.
  have hc := pc_cond hpc1
  rw [eval_cwCond,
    show (Sym.load 0 1776 8).eval (r.env m (fun _ ↦ 0) 0) = loW r.digest from hlo,
    show (Sym.load 0 1784 8).eval (r.env m (fun _ ↦ 0) 0) = hiW r.digest from hhi, ← hV,
    b11_next] at hc
  cases hcw : isCodeword (leNat r.digest)
  · rw [hcw] at hc
    simp only [Bool.not_false, ↓reduceIte] at hc
    rw [labelAt r hp b51_in_code (l := label_28) rfl] at hc
    refine pc_at hc (Eventually.mono (fail_return r hp hpre st1.data
      (Run.Frame.of_match r hpre hF hm1 hwf ssp hfw)) fun st h ↦ .inl ⟨?_, h⟩)
    simp only [codeword, hcw, Bool.false_eq_true, ↓reduceIte]
  rw [hcw] at hc
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  -- `b12`: the loop's start.
  refine Sym.exec_at (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) hx2 hwf
    (fun _ h ↦ by cases h) hc hm1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [Nat.add_assoc, b12_next] at hpc2
  have hdm : st2.data.dmem = m.dmem := hm2.dmem_eq hwf smem
  have hA0 : AtDigits r (loW r.digest) (hiW r.digest) 0 st2.data :=
    ⟨Run.Frame.of_match r hpre hF hm2 hwf ssp2 (by simp [Run.frameWrites, smem]),
      by rw [Run.Inputs, hdm]; exact hI, fun _ h ↦ by simp [digitsPre] at h,
      (hm2.regs .rdx _ sdx).trans hlo, (hm2.regs .rsi _ ssi).trans hhi, regIs_lit hm2 sax,
      regIs_ptr hm2 sdi, regIs_reg hm2 s13 h13, regIs_reg hm2 sbp hbp⟩
  -- `b13`: the digits; `b14`: the chains' registers.
  refine pc_at hpc2 (Eventually.bind (loop_run r hp hpre 32 0 rfl (by decide) st2.data hA0)
    fun st3 ⟨hpc3, hF3, hI3, hD3, _, _, _, _, h13', hbp'⟩ ↦ pc_at hpc3 ?_)
  rw [← hV, ← digits_eq] at hD3
  exact Eventually.mono (b14_spec r hp hpre (by rw [digits_eq, length_digitsPre]) hF3 hI3 hD3
    h13' hbp') fun st ⟨hpc, hch⟩ ↦ .inr ⟨_, by simp only [codeword, hcw, ↓reduceIte], hpc, hch⟩

end

end NativeRustcX64.XmssVerifyProof

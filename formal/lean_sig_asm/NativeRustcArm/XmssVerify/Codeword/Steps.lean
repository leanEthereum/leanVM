module

public import NativeRustcArm.XmssVerify.Codeword.Number
public import NativeRustcArm.XmssVerify.Codeword.Popcount
public import NativeRustcArm.XmssVerify.Epilogue

/-!
# The codeword's blocks around the loop

`b11` returns 0 through `b44` if the digest `2⁶⁴ hi + lo` is not a codeword, else falls into `b12`
with its words in X8, X9 (`b11_step`, `AtB12`); `b12` stores the path's address and `e` and sets
up the loop's turn 0 (`b12_step`); `b14`, after the loop, sets the chains' registers and jumps to
`b16` (`b14_step`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- **At `b12`** with the digest's words `lo`, `hi` in X9, X8: the frame, the inputs, X21 the
leaf index, X22 the path, X25 `base + 4528`, X26 the key. -/
def AtB12 (r : Run) (lo hi : BitVec 64) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ Run.RegIs m .X8 hi ∧ Run.RegIs m .X9 lo ∧
    Run.RegIs m .X21 r.e.toUInt64.toBitVec ∧ Run.RegIs m .X22 (r.off 1084) ∧
    Run.RegIs m .X25 (r.off 4528) ∧ Run.RegIs m .X26 (r.off 16)

end

public section

variable [NativeRustcArm.Host]

/-- **`b11`**: with the digest's words `lo`, `hi` at `2704`, `2712`, the machine returns 0 if
`2⁶⁴ hi + lo` is not a codeword, else reaches `b12`. -/
theorem b11_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) (m : MachineData)
    (h : r.AtCodeword m) {lo hi : BitVec 64} (hlo : (r.env m).load 0 2704 8 = lo)
    (hhi : (r.env m).load 0 2712 8 = hi) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      (isCodeword (2 ^ 64 * hi.toNat + lo.toNat) = false ∧ r.Done false st) ∨
        (isCodeword (2 ^ 64 * hi.toNat + lo.toNat) = true ∧ st.pc = r.pc b12Offset ∧
          AtB12 r lo hi st.data)) ⟨m, r.pc b11Offset⟩ := by
  obtain ⟨hF, hI, -, h21, h22, h25, h26⟩ := h
  have hok := ok11_true
  rw [ok11] at hok
  rcases hx : exec b11 frameS with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    List.isEmpty_iff, and_assoc] at hok
  obtain ⟨rfl, hmem, hsp, hs29, hs8, hs9, hs21, hs22, hs25, hs26⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 4688)])
    (labels := []) (bounds := []) (aliases := []) ⟨hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b11_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ ?_
  have hF' : r.Frame st.data :=
    Run.Frame.of_match r hpre hF hm' hwf hsp hs29 (by simp [Run.frameWrites, hmem])
  have hpc' := pc_cond hpc
  rw [eval_testSym, hlo, hhi] at hpc'
  cases hc : isCodeword (2 ^ 64 * hi.toNat + lo.toNat)
  · rw [hc, Bool.not_false, NativeRustcArm.Sym.ite_pos rfl, labelAt r hp b44_in_code rfl] at hpc'
    exact pc_at hpc' (Eventually.mono (fail_return r hp hpre st.data hF') fun _ hd ↦ .inl ⟨rfl, hd⟩)
  · rw [hc, Bool.not_true, NativeRustcArm.Sym.ite_neg Bool.false_ne_true, b11_next] at hpc'
    have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
    refine .done _ (.inr ⟨rfl, hpc', hF', by unfold Run.Inputs; rw [hd]; exact hI, ?_, ?_,
      regIs_reg hm' hs21 h21, regIs_reg hm' hs22 h22, regIs_reg hm' hs25 h25,
      regIs_reg hm' hs26 h26⟩)
    · unfold Run.RegIs
      rw [hm'.regs .X8 _ hs8]
      exact hhi
    · unfold Run.RegIs
      rw [hm'.regs .X9 _ hs9]
      exact hlo

/-- **`b12`**: the path's address and `e` stored at `0` and `8`, the loop's turn 0. -/
theorem b12_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {lo hi : BitVec 64} (m : MachineData) (h : AtB12 r lo hi m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b13Offset ∧ AtDigits r lo hi 0 st.data) ⟨m, r.pc b12Offset⟩ := by
  obtain ⟨hF, hI, h8, h9, h21, h22, h25, h26⟩ := h
  have hok := ok12_true
  rw [ok12] at hok
  rcases hx : exec b12 frameS with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    and_assoc] at hok
  obtain ⟨rfl, hsp, hs29, hc22, hc21, hn16, hfw, hs10, hs11, hs12, hs8, hs9, hs25, hs26⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 4688)])
    (labels := []) (bounds := []) (aliases := []) ⟨hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b12_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [← b12_next]
    exact hpc
  have w0 := frame_write_val hm' (o := 0) (n := 8) (by omega) hc22
  have w8 := frame_write_val hm' (o := 8) (n := 8) (by omega) hc21
  rw [show (Sym.reg .X22).eval (r.env m) = r.off 1084 from h22,
    ← Hasher.wordBytes_ofBitVec] at w0
  rw [show (Sym.reg .X21).eval (r.env m) = r.e.toUInt64.toBitVec from h21,
    ← Hasher.wordBytes_ofBitVec] at w8
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf hsp hs29 hfw,
    inputs_kept hpre hm' hwf (noWriteIn_mono hn16 le_rfl (by omega)) hI, w0, w8,
    fun i hi ↦ absurd hi (by simp [length_digitsPre]), regIs_reg hm' hs8 h8, regIs_reg hm' hs9 h9,
    ?_, regIs_lit hm' hs10, ?_, regIs_reg hm' hs25 h25, regIs_reg hm' hs26 h26⟩
  · unfold Run.RegIs
    rw [hm'.regs .X11 _ hs11]
    show UnOp.apply (.ubfm 63 62) .W64 (m.regs.getXReg .X8).toBitVec = _
    rw [ubfm_lsl1, h8]
  · unfold Run.RegIs
    rw [hm'.regs .X12 _ hs12]
    exact eval_orr_2640 r hpre m

/-- **`b14`**: from the loop's end, the chains' state at `b16` with the 64 digits. -/
theorem b14_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {lo hi : BitVec 64} (m : MachineData) (h : AtDigits r lo hi 16 m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦ st.pc = r.pc b16Offset ∧
      r.AtChains (digits (2 ^ 64 * hi.toNat + lo.toNat)) st.data) ⟨m, r.pc b14Offset⟩ := by
  obtain ⟨hF, hI, hW0, hW8, hD, -, -, -, -, -, h25, h26⟩ := h
  have hok := ok14_true
  rw [ok14] at hok
  rcases hx : exec b14 frameS with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    List.isEmpty_iff, and_assoc] at hok
  obtain ⟨rfl, hmem, hsp, hs29, hs10, hs19, hs28, hs23, hs27, hs25, hs26⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 4688)])
    (labels := []) (bounds := []) (aliases := []) ⟨hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b14_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · have hpc' : st.pc = Labels.label label_7 := hpc
    rw [hpc']
    exact labelAt r hp b16_in_code rfl
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  refine ⟨by simp [digits],
    Run.Frame.of_match r hpre hF hm' hwf hsp hs29 (by simp [Run.frameWrites, hmem]),
    by unfold Run.Inputs; rw [hd]; exact hI, by rw [hd, ← digitsPre_64]; exact hD,
    regIs_ptr hm' hs10, regIs_lit hm' hs27, regIs_ptr hm' hs28, regIs_ptr hm' hs19,
    regIs_lit hm' hs23, regIs_reg hm' hs25 h25, regIs_reg hm' hs26 h26,
    by unfold Run.WordAt; rw [hd]; exact hW0, by unfold Run.WordAt; rw [hd]; exact hW8⟩

end

end NativeRustcArm.XmssVerifyProof.Codeword

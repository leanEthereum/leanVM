module

public import NativeRustcX64.XmssVerify.Codeword.Exec

/-!
# The digits' loop `b13`

`b13` (`.LXmssVerify_4`) runs 32 turns over the digest's words `lo` (RDX) and `hi` (RSI): turn
`j` stores the digits `2 j`, `2 j + 1` of `hi · 2⁶⁴ + lo` at `1680 + 2 j` (`AtDigits`,
`loop_step`), and after the last the machine is at `b14` with the 64 digits at `1680`
(`loop_run`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- **At turn `j` of the digits' loop** over the digest's words `lo`, `hi`: the frame, the key
and the signature, the first `2 j` digits at `1680`; RDX `lo`, RSI `hi`, RAX `4 j`, RDI the
frame's byte `1681 + 2 j`, R13 the leaf index, RBP `P`'s address. -/
def AtDigits (r : Run) (lo hi : BitVec 64) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧
    BytesAt m.dmem (r.off 1680) (digitsPre (hi.toNat * 2 ^ 64 + lo.toNat) (2 * j)) ∧
    Run.RegIs m .rdx lo ∧ Run.RegIs m .rsi hi ∧ Run.RegIs m .rax (BitVec.ofNat 64 (4 * j)) ∧
    Run.RegIs m .rdi (r.off (1681 + 2 * j)) ∧ Run.RegIs m .r13 r.eReg ∧
    Run.RegIs m .rbp (r.off 96)

end

public section

theorem length_sigMem (r : Run) : (Xmss.sigMem r.sig).length = 1556 :=
  Xmss.SigMemBytes.length_sigMem r.sigB r.hsig

variable [Host]

/-- **A turn of the loop**: turn `j` stores the digits `2 j`, `2 j + 1` and goes back to the
loop's head, or on to `b14` after the last. -/
theorem loop_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {lo hi : BitVec 64} {j : Nat} (hj : j < 32) (m : MachineData) (hA : AtDigits r lo hi j m) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = (if j + 1 = 32 then r.pc b14Offset else r.pc b13Offset) ∧
        AtDigits r lo hi (j + 1) st.data) ⟨m, r.pc b13Offset⟩ := by
  obtain ⟨hF, ⟨hpk, hsig⟩, hD, hdx, hsi, hax, hdi, h13, hbp⟩ := hA
  have hok := loopOk_all j hj
  unfold loopOk at hok
  rcases hx : exec b13 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, sax, sdi, sdx, ssi, s13, sbp, ssp, hfw, c0, c1, n0, n1⟩ := hok
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0)
    (known := [(.rax, .lit (4 * j)), (.rdi, .ptr 0 ((1681 + 2 * j : Nat) : Int))]) (labels := [])
    (bounds := []) (aliases := []) ⟨known_lit hax, known_ptr hdi, trivial⟩ trivial trivial trivial
  refine blk r hp b13_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [pc_cond hpc, b13_next]
    by_cases hj1 : j + 1 = 32
    · simp [SBool.eval, hj1]
    · simp [SBool.eval, hj1, show j ≠ 31 by omega, labelAt r hp b13_in_code (l := label_4) rfl]
  have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
    r.bytesAt_kept (m := m) (m' := st.data) hpre hm' hwf (o := o) (bs := bs) ho hb hn
  -- The two digits the turn stores.
  have hV : ((r.env m (fun _ ↦ 0) 0).regs .rsi).toNat * 2 ^ 64 +
      ((r.env m (fun _ ↦ 0) 0).regs .rdx).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
    show (reg m .rsi).toNat * 2 ^ 64 + (reg m .rdx).toNat = _
    rw [hsi, hdx]
  have d0 := frame_write_val hm' (o := 1680 + 2 * j) (n := 1) (by rw [Run.frameRegion_eq]; omega) c0
  have d1 := frame_write_val hm' (o := 1681 + 2 * j) (n := 1) (by rw [Run.frameRegion_eq]; omega) c1
  simp only [List.range_one, List.map_cons, List.map_nil] at d0 d1
  rw [byteOf_byteS _ (by omega) hV] at d0
  rw [byteOf_byteS _ (by omega) hV] at d1
  have hD' : BytesAt st.data.dmem (r.off 1680)
      (digitsPre (hi.toNat * 2 ^ 64 + lo.toNat) (2 * (j + 1))) := by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, digitsPre_succ2, show 2 * (2 * j) = 4 * j by ring,
      show 2 * (2 * j + 1) = 4 * j + 2 by ring]
    refine BytesAt.cat (kept (by rw [length_digitsPre]; omega) hD
      (noWriteIn_mono n0 (by omega) (by rw [length_digitsPre]; omega)))
      (BytesAt.cat (a := [_]) d0 d1 (by rw [List.length_singleton]; omega))
      (by rw [length_digitsPre])
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf ssp hfw,
    ⟨kept (by rw [r.hpk]; omega) hpk (noWriteIn_mono n0 (by omega) (by rw [r.hpk]; omega)),
      kept (by rw [length_sigMem r]; omega) hsig
        (noWriteIn_mono n1 (by omega) (by rw [length_sigMem r]; omega))⟩,
    hD', regIs_reg hm' sdx hdx, regIs_reg hm' ssi hsi, ?_, ?_, regIs_reg hm' s13 h13,
    regIs_reg hm' sbp hbp⟩
  · rw [show 4 * (j + 1) = 4 * j + 4 by ring]
    exact regIs_lit hm' sax
  · rw [show 1681 + 2 * (j + 1) = 1683 + 2 * j by ring]
    exact regIs_ptr hm' sdi

/-- **The loop**: from turn `j` the machine reaches `b14` with the 64 digits at `1680`. -/
theorem loop_run (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {lo hi : BitVec 64} : ∀ n j, j + n = 32 → 0 < n → ∀ m, AtDigits r lo hi j m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b14Offset ∧ AtDigits r lo hi 32 st.data) ⟨m, r.pc b13Offset⟩ := by
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hjn _ m hA
    refine Eventually.bind (loop_step r hp hpre (by omega) m hA) fun st ⟨hpc, hA'⟩ ↦ ?_
    by_cases hj : j + 1 = 32
    · rw [Sym.ite_pos hj] at hpc
      rw [hj] at hA'
      exact .done _ ⟨hpc, hA'⟩
    · rw [Sym.ite_neg hj] at hpc
      exact pc_at hpc (ih (j + 1) (by omega) (by omega) st.data hA')

end

end NativeRustcX64.XmssVerifyProof.Codeword

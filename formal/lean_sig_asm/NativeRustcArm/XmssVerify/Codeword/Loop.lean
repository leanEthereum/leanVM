module

public import NativeRustcArm.XmssVerify.Codeword.Digits

/-!
# The digits' loop `b7`

`b7` (`.LXmssVerify_4`) runs 18 turns; turn `j` writes the four digits of the digest's byte `j` at
the frame's `3264 + 4 j ..` and writes nothing else (`loopOk_all`). `AtDigits` is the state at
turn `j`; `loop_step` runs one turn, `loop_run` the remaining ones: at `b8` the 72 digits
`digits r.digest` are at `3264` (`digitsPre_72`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- **At turn `j` of the digits' loop** (`b7`): the frame, the inputs, the digest at `4744`, `e` at
`8`, the chain values' address at `16`, `e` big-endian at `28`, the first `4 j` digits at `3264`;
X8 the frame's `3267 + 4 j`, X9 `4744 + j`, X10 `72 - 4 j`, X23 `base + 4720`, X28
`base + 3264`. -/
def AtDigits (r : Run) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 4744) r.digest ∧ r.WordAt m 8 r.e.toUInt64 ∧
    r.WordAt m 16 (r.addr 648) ∧ BytesAt m.dmem (r.off 28) (be32 r.e) ∧
    BytesAt m.dmem (r.off 3264) (digitsPre r.digest (4 * j)) ∧
    Run.RegIs m .X8 (r.off (3267 + 4 * j)) ∧ Run.RegIs m .X9 (r.off (4744 + j)) ∧
    Run.RegIs m .X10 (BitVec.ofNat 64 (72 - 4 * j)) ∧ Run.RegIs m .X23 (r.off 4720) ∧
    Run.RegIs m .X28 (r.off 3264)

end

public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- Turn `j`'s write of digit `4 j + t`. -/
theorem findWrite_loopWrites (j t : Nat) (ht : t < 4) :
    findWrite 0 (3264 + 4 * j + t) (loopWrites j) =
      some (digitSym t (.load 0 (4744 + j) 1), 0) := by
  interval_cases t <;> simp [findWrite, loopWrites, List.range_succ]

section
variable {r : Run} [Labels]

/-- **The inputs are kept** by a block that writes nothing in the frame's `32 .. 1966`. -/
theorem inputs_kept (hpre : r.Pre) {m m' : MachineData} {S : SState}
    (hm : Match (r.env m) S m') (hwf : (r.env m).WF) (hn : Run.noWriteIn S 32 1934 = true)
    (h : r.Inputs m) : r.Inputs m' := by
  refine ⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; omega) h.1 ?_,
    r.bytesAt_kept hpre hm hwf (by rw [length_sigMem']; omega) h.2 ?_⟩
  · rw [r.hpk]
    exact noWriteIn_mono hn le_rfl (by omega)
  · rw [length_sigMem']
    exact noWriteIn_mono hn (by omega) (by omega)

/-- **A word of the frame is kept** by a block that does not write it. -/
theorem wordAt_kept (hpre : r.Pre) {m m' : MachineData} {S : SState}
    (hm : Match (r.env m) S m') (hwf : (r.env m).WF) {o : Nat} {v : UInt64} (ho : o + 8 ≤ 5184)
    (hn : Run.noWriteIn S o 8 = true) (h : r.WordAt m o v) : r.WordAt m' o v :=
  r.bytesAt_kept hpre hm hwf (by rw [length_wordBytes]; exact ho) h
    (by rw [length_wordBytes]; exact hn)

omit [Labels] in
/-- The executor's environment's registers. -/
theorem env_regs (m : MachineData) (y : XReg) : (r.env m).regs y = (m.regs.getXReg y).toBitVec :=
  rfl

/-- **Turn `j`'s digits**: the four bytes at `3264 + 4 j` are the digits `4 j .. 4 j + 3`. -/
theorem digits_turn {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m') {j : Nat}
    (hj : j < 18) (hS : S.mem = loopWrites j) (hD : BytesAt m.dmem (r.off 4744) r.digest) :
    BytesAt m'.dmem (r.off (3264 + 4 * j))
      ((List.range 4).map fun t ↦ digit r.digest (4 * j + t)) := by
  intro t ht
  simp only [List.length_map, List.length_range] at ht
  rw [r.off_add, show r.off (3264 + 4 * j + t) = r.base + BitVec.ofNat 64 (3264 + 4 * j + t) from rfl,
    hm.mem 0 r.base 5184 rfl _ (by omega)]
  simp only [memByte, hS, findWrite_loopWrites j t ht, List.getElem_map, List.getElem_range]
  apply congrArg some
  rw [byteOf_digitSym _ (L := .load 0 (4744 + j) 1) (b := r.digest.getD j 0)
      (load_digest_byte r hD (by omega)) ht, digit,
    show (4 * j + t) / 4 = j by omega, show (4 * j + t) % 4 = t by omega]

end

variable [NativeRustcArm.Host]

/-- **A turn of the loop**: turn `j` writes the digits `4 j .. 4 j + 3`, and goes back to the
loop's head, or on to `b8` after the last. -/
theorem loop_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {j : Nat}
    (hj : j < 18) (m : MachineData) (h : AtDigits r j m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = (if j + 1 = 18 then r.pc b8Offset else r.pc b7Offset) ∧
        AtDigits r (j + 1) st.data) ⟨m, r.pc b7Offset⟩ := by
  obtain ⟨hF, hI, hD, hWe, hW16, hE, hX, h8, h9, h10, h23, h28⟩ := h
  have hok := loopOk_all j hj
  rw [loopOk] at hok
  rcases hx : exec b7 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    and_assoc] at hok
  obtain ⟨rfl, hs8, hs9, hs10, hs23, hs28, hs29, hsp, hmem, hnlo, hnhi, hfw⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0)
    (known := [(.X8, .ptr 0 ((3267 + 4 * j : Nat) : Int)), (.X9, .ptr 0 ((4744 + j : Nat) : Int)),
      (.X10, .lit (72 - 4 * j)), (.X29, .ptr 0 5088)]) (labels := []) (bounds := [])
    (aliases := []) ⟨known_ptr h8, known_ptr h9, known_lit h10, hF.2.1, trivial⟩ trivial trivial
    trivial
  refine blk r hp b7_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [pc_cond hpc, b7_next]
    by_cases hj1 : j + 1 = 18
    · simp [SBool.eval, hj1]
    · simp only [SBool.eval, hj1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact labelAt r hp b7_in_code rfl
  have hlo : ∀ {o n : Nat}, o + n ≤ 3264 + 4 * j → Run.noWriteIn S o n = true :=
    fun h ↦ noWriteIn_mono hnlo (Nat.zero_le _) (by omega)
  have hhi : ∀ {o n : Nat}, 3268 + 4 * j ≤ o → o + n ≤ 5184 → Run.noWriteIn S o n = true :=
    fun h1 h2 ↦ noWriteIn_mono hnhi h1 (by omega)
  have hX' : BytesAt st.data.dmem (r.off 3264) (digitsPre r.digest (4 * (j + 1))) := by
    rw [digitsPre_succ]
    refine BytesAt.cat (r.bytesAt_kept hpre hm' hwf (by rw [length_digitsPre]; omega) hX
      (by rw [length_digitsPre]; exact hlo (by omega)))
      (digits_turn hm' hj hmem hD) (by rw [length_digitsPre])
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf hsp hs29 hfw,
    inputs_kept hpre hm' hwf (hlo (by omega)) hI,
    r.bytesAt_kept hpre hm' hwf (by rw [length_digest]; omega) hD
      (by rw [length_digest]; exact hhi (by omega) (by omega)),
    wordAt_kept hpre hm' hwf (by omega) (hlo (by omega)) hWe,
    wordAt_kept hpre hm' hwf (by omega) (hlo (by omega)) hW16,
    r.bytesAt_kept hpre hm' hwf (by rw [length_be32]; omega) hE
      (by rw [length_be32]; exact hlo (by omega)), hX', ?_, ?_, ?_,
    regIs_reg hm' hs23 h23, regIs_reg hm' hs28 h28⟩
  · rw [show 3267 + 4 * (j + 1) = 3271 + 4 * j by ring]
    exact regIs_ptr hm' hs8
  · rw [show 4744 + (j + 1) = 4745 + j by ring]
    exact regIs_ptr hm' hs9
  · rw [show 72 - 4 * (j + 1) = 68 - 4 * j by omega]
    exact regIs_lit hm' hs10

/-- **The loop**: from turn `j < 18`, the machine reaches `b8` with the 72 digits at `3264`. -/
theorem loop_run (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) :
    ∀ n j, j + n = 18 → 0 < n → ∀ m, AtDigits r j m →
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun st ↦ st.pc = r.pc b8Offset ∧ AtDigits r 18 st.data) ⟨m, r.pc b7Offset⟩ := by
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hjn _ m h
    refine Eventually.bind (loop_step r hp hpre (by omega) m h) fun st ⟨hpc, h'⟩ ↦ ?_
    by_cases hj : j + 1 = 18
    · rw [NativeRustcArm.Sym.ite_pos hj] at hpc
      rw [hj] at h'
      exact .done _ ⟨hpc, h'⟩
    · rw [NativeRustcArm.Sym.ite_neg hj] at hpc
      exact pc_at hpc (ih (j + 1) (by omega) (by omega) st.data h')

end

end NativeRustcArm.XmssVerifyProof.Codeword

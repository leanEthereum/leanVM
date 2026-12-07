module

public import NativeRustcArm.XmssVerify.Codeword.Digits

/-!
# The digits' loop `b13`

`b13` (`.LXmssVerify_4`) runs 16 turns; turn `j` writes the digits `4 j .. 4 j + 3` of the
digest `2⁶⁴ hi + lo` at the frame's `2640 + 4 j ..` and writes nothing else (`loopOk_all`).
`AtDigits` is the state at turn `j`; `loop_step` runs one turn, `loop_run` the remaining ones: at
`b14` the 64 digits `digits (2⁶⁴ hi + lo)` are at `2640` (`digitsPre_64`).
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- Digit `i` of the number `D`, the byte `digits D` holds. -/
def digitByte (D i : Nat) : UInt8 := UInt8.ofNat (D >>> (2 * i) &&& 3)

/-- The first `n` digits of `D`. -/
def digitsPre (D n : Nat) : List UInt8 := (List.range n).map (digitByte D)

/-- **At turn `j` of the digits' loop** (`b13`) of the digest `2⁶⁴ hi + lo`: the frame, the
inputs, the path's address and `e` at `0` and `8`, the first `4 j` digits at `2640`; X8, X9 the
digest's words, X11 `hi << 1`, X10 `8 j`, X12 the frame's `2641 + 4 j`, X25 `base + 4528`, X26
the key. -/
def AtDigits (r : Run) (lo hi : BitVec 64) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 0 (r.addr 1084) ∧ r.WordAt m 8 r.e.toUInt64 ∧
    BytesAt m.dmem (r.off 2640) (digitsPre (2 ^ 64 * hi.toNat + lo.toNat) (4 * j)) ∧
    Run.RegIs m .X8 hi ∧ Run.RegIs m .X9 lo ∧ Run.RegIs m .X11 (hi <<< 1) ∧
    Run.RegIs m .X10 (BitVec.ofNat 64 (8 * j)) ∧ Run.RegIs m .X12 (r.off (2641 + 4 * j)) ∧
    Run.RegIs m .X25 (r.off 4528) ∧ Run.RegIs m .X26 (r.off 16)

end

public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

theorem length_digitsPre (D n : Nat) : (digitsPre D n).length = n := by simp [digitsPre]

theorem digitsPre_succ (D j : Nat) : digitsPre D (4 * (j + 1)) =
    digitsPre D (4 * j) ++ (List.range 4).map fun t ↦ digitByte D (4 * j + t) := by
  rw [digitsPre, show 4 * (j + 1) = 4 * j + 4 by ring, List.range_add, List.map_append,
    List.map_map]
  rfl

/-- All the digits. -/
theorem digitsPre_64 (D : Nat) : digitsPre D 64 = digits D := rfl

/-- Turn `j`'s write of digit `4 j + t`. -/
theorem findWrite_loopWrites (j t : Nat) (ht : t < 4) :
    findWrite 0 (2640 + 4 * j + t) (loopWrites j) = some (digitSym (8 * j + 2 * t), 0) := by
  interval_cases t <;> simp [findWrite, loopWrites]

section
variable {r : Run} [Labels]

/-- **The inputs are kept** by a block that writes nothing in the frame's `16 .. 1616`. -/
theorem inputs_kept (hpre : r.Pre) {m m' : MachineData} {S : SState}
    (hm : Match (r.env m) S m') (hwf : (r.env m).WF) (hn : Run.noWriteIn S 16 1600 = true)
    (h : r.Inputs m) : r.Inputs m' := by
  have hs : (sigMem r.sig).length = 1556 := SigMemBytes.length_sigMem r.sigB r.hsig
  refine ⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; omega) h.1 ?_,
    r.bytesAt_kept hpre hm hwf (by rw [hs]; omega) h.2 ?_⟩
  · rw [r.hpk]
    exact noWriteIn_mono hn le_rfl (by omega)
  · rw [hs]
    exact noWriteIn_mono hn (by omega) (by omega)

/-- **A word of the frame is kept** by a block that does not write it. -/
theorem wordAt_kept (hpre : r.Pre) {m m' : MachineData} {S : SState}
    (hm : Match (r.env m) S m') (hwf : (r.env m).WF) {o : Nat} {v : UInt64} (ho : o + 8 ≤ 4784)
    (hn : Run.noWriteIn S o 8 = true) (h : r.WordAt m o v) : r.WordAt m' o v :=
  r.bytesAt_kept hpre hm hwf (by rw [length_wordBytes]; exact ho) h
    (by rw [length_wordBytes]; exact hn)

omit [Labels] in
/-- The executor's environment's registers. -/
theorem env_regs (m : MachineData) (y : XReg) : (r.env m).regs y = (m.regs.getXReg y).toBitVec :=
  rfl

/-- **Turn `j`'s digits**: the four bytes at `2640 + 4 j` are the digits `4 j .. 4 j + 3`. -/
theorem digits_turn {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m') {j : Nat}
    (hj : j < 16) (hS : S.mem = loopWrites j) {lo hi : BitVec 64} (h8 : Run.RegIs m .X8 hi)
    (h9 : Run.RegIs m .X9 lo) (h11 : Run.RegIs m .X11 (hi <<< 1)) :
    BytesAt m'.dmem (r.off (2640 + 4 * j))
      ((List.range 4).map fun t ↦ digitByte (2 ^ 64 * hi.toNat + lo.toNat) (4 * j + t)) := by
  intro t ht
  simp only [List.length_map, List.length_range] at ht
  have h11' : (r.env m).regs .X11 = (r.env m).regs .X8 <<< 1 := by
    rw [env_regs, env_regs, h11, h8]
  rw [r.off_add, show r.off (2640 + 4 * j + t) = r.base + BitVec.ofNat 64 (2640 + 4 * j + t) from rfl,
    hm.mem 0 r.base 4784 rfl _ (by omega)]
  simp only [memByte, hS, findWrite_loopWrites j t ht, List.getElem_map, List.getElem_range]
  apply congrArg some
  rw [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_digitSym _ h11' (by omega) (by omega),
    env_regs, env_regs, h8, h9, digitByte, show (3 : Nat) = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm (2 ^ 64), show 8 * j + 2 * t = 2 * (4 * j + t) by ring]

end

variable [NativeRustcArm.Host]

/-- **A turn of the loop**: turn `j` writes the digits `4 j .. 4 j + 3`, and goes back to the
loop's head, or on to `b14` after the last. -/
theorem loop_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {lo hi : BitVec 64} {j : Nat} (hj : j < 16) (m : MachineData) (h : AtDigits r lo hi j m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = (if j + 1 = 16 then r.pc b14Offset else r.pc b13Offset) ∧
        AtDigits r lo hi (j + 1) st.data) ⟨m, r.pc b13Offset⟩ := by
  obtain ⟨hF, hI, hW0, hW8, hD, h8, h9, h11, h10, h12, h25, h26⟩ := h
  have hok := loopOk_all j hj
  rw [loopOk] at hok
  rcases hx : exec b13 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    and_assoc] at hok
  obtain ⟨rfl, hs10, hs12, hs8, hs9, hs11, hs25, hs26, hs29, hsp, hmem, hnw, hfw⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0)
    (known := [(.X10, .lit (8 * j)), (.X12, .ptr 0 ((2641 + 4 * j : Nat) : Int)),
      (.X29, .ptr 0 4688)]) (labels := []) (bounds := []) (aliases := [])
    ⟨known_lit h10, known_ptr h12, hF.2.1, trivial⟩ trivial trivial trivial
  refine blk r hp b13_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [pc_cond hpc, b13_next]
    by_cases hj1 : j + 1 = 16
    · simp [SBool.eval, hj1]
    · simp only [SBool.eval, hj1, bne_iff_ne, ne_eq, not_false_eq_true,
        ↓reduceIte]
      exact labelAt r hp b13_in_code rfl
  have hD' : BytesAt st.data.dmem (r.off 2640)
      (digitsPre (2 ^ 64 * hi.toNat + lo.toNat) (4 * (j + 1))) := by
    rw [digitsPre_succ]
    refine BytesAt.cat (r.bytesAt_kept hpre hm' hwf (by rw [length_digitsPre]; omega) hD
      (by rw [length_digitsPre]; exact noWriteIn_mono hnw (by omega) (by omega)))
      (digits_turn hm' hj hmem h8 h9 h11) (by rw [length_digitsPre])
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf hsp hs29 hfw,
    inputs_kept hpre hm' hwf (noWriteIn_mono hnw (by omega) (by omega)) hI,
    wordAt_kept hpre hm' hwf (by omega) (noWriteIn_mono hnw le_rfl (by omega)) hW0,
    wordAt_kept hpre hm' hwf (by omega) (noWriteIn_mono hnw (by omega) (by omega)) hW8, hD',
    regIs_reg hm' hs8 h8, regIs_reg hm' hs9 h9, regIs_reg hm' hs11 h11, ?_, ?_,
    regIs_reg hm' hs25 h25, regIs_reg hm' hs26 h26⟩
  · rw [show 8 * (j + 1) = 8 * j + 8 by ring]
    exact regIs_lit hm' hs10
  · rw [show 2641 + 4 * (j + 1) = 2645 + 4 * j by ring]
    exact regIs_ptr hm' hs12

/-- **The loop**: from turn `j < 16`, the machine reaches `b14` with the 64 digits at `2640`. -/
theorem loop_run (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre)
    {lo hi : BitVec 64} : ∀ n j, j + n = 16 → 0 < n → ∀ m, AtDigits r lo hi j m →
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun st ↦ st.pc = r.pc b14Offset ∧ AtDigits r lo hi 16 st.data) ⟨m, r.pc b13Offset⟩ := by
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hjn _ m h
    refine Eventually.bind (loop_step r hp hpre (by omega) m h) fun st ⟨hpc, h'⟩ ↦ ?_
    by_cases hj : j + 1 = 16
    · rw [NativeRustcArm.Sym.ite_pos hj] at hpc
      rw [hj] at h'
      exact .done _ ⟨hpc, h'⟩
    · rw [NativeRustcArm.Sym.ite_neg hj] at hpc
      exact pc_at hpc (ih (j + 1) (by omega) (by omega) st.data h')

end

end NativeRustcArm.XmssVerifyProof.Codeword

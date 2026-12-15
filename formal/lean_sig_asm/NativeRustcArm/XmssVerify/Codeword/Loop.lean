module

public import NativeRustcArm.XmssVerify.Codeword.Digits

/-!
# The digits' loop `b6`

The codeword's blocks write only the frame's `WriteArea`: the spill slots `16 .. 448` and `456 .. 464`, the digits'
copy at `2776` and the digits' buffer at `4456` (`sameOutside_area`), so every other frame fact of
the machine at `b5` is kept (`bytesAt_area`). `AtDigits r m₀ j` is the state at turn `j` of the
loop, from the machine `m₀` at `b5`: the frame, the bytes outside the `WriteArea` those of `m₀`, the
digest at `6168`, the first `4 j` digits at `4456`, X8 `4 j`, X19 the digest's byte `j`, X23
`4456`, X27 `2856`, X24 `6144`. `loop_step` runs one turn and `loop_run` the remaining ones: at
`b7` the 80 digits `digitsPre r.digest 80` are at `4456`.
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- **The bytes the codeword's blocks may write**: the spill slots, the digits' copy and the
digits' buffer. -/
def WriteArea (r : Run) (p : BitVec 64) : Prop :=
  InRange (r.off 16) 432 p ∨ InRange (r.off 456) 8 p ∨ InRange (r.off copyAt) 80 p ∨ InRange (r.off digitsAt) 80 p

/-- **At `b5`**: the frame, the digest at `6168`, X19 the digest, X23 the digits' buffer `4456`, X27
`2856`, X24 `6144`. -/
def AtSum (r : Run) (m : MachineData) : Prop :=
  r.Frame m ∧ BytesAt m.dmem (r.off digestAt) r.digest ∧ Run.RegIs m .X19 (r.off digestAt) ∧
    Run.RegIs m .X23 (r.off digitsAt) ∧ Run.RegIs m .X27 (r.off 2856) ∧
    Run.RegIs m .X24 (r.off 6144)

/-- **At turn `j` of the digits' loop** (`b6`), from the machine `m₀` at `b5`. -/
def AtDigits (r : Run) (m₀ : MachineData) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ SameOutside m₀.dmem m.dmem (WriteArea r) ∧ BytesAt m.dmem (r.off digestAt) r.digest ∧
    BytesAt m.dmem (r.off digitsAt) (digitsPre r.digest (4 * j)) ∧
    Run.RegIs m .X8 (BitVec.ofNat 64 (4 * j)) ∧ Run.RegIs m .X19 (r.off (digestAt + j)) ∧
    Run.RegIs m .X23 (r.off digitsAt) ∧ Run.RegIs m .X27 (r.off 2856) ∧
    Run.RegIs m .X24 (r.off 6144)

end

public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- Turn `j`'s write of digit `4 j + t`. -/
theorem findWrite_loopWrites (j t : Nat) (ht : t < 4) :
    findWrite 0 (digitsAt + 4 * j + t) (loopWrites j) =
      some (digitSym t (.load 0 (digestAt + j) 1), 0) := by
  interval_cases t <;> simp [findWrite, loopWrites, List.range_succ, digitsAt]

/-- **The digest's byte `j`**, as the loop loads it. -/
theorem length_digest (r : Run) : r.digest.length = 32 := by
  rw [Run.digest, messageDigest, length_hashBytes]

section
variable [Labels]

/-- **The digest's byte `j`** the loop loads. -/
theorem load_digest_byte (r : Run) {m : MachineData}
    (h : BytesAt m.dmem (r.off digestAt) r.digest) {j : Nat} (hj : j < 32) :
    (r.env m).load 0 (digestAt + j) 1 = BitVec.ofNat 64 (r.digest.getD j 0).toNat :=
  load_byte (r.env m) h (by rw [length_digest]; exact hj)

end

section
variable {r : Run} [Labels]

/-- **Turn `j`'s digits**: the four bytes at `4456 + 4 j` are the digits `4 j .. 4 j + 3`. -/
theorem digits_turn {m m' : MachineData} {S : SState} (hm : Match (r.env m) S m') {j : Nat}
    (hj : j < 20) (hS : S.mem = loopWrites j) (hD : BytesAt m.dmem (r.off digestAt) r.digest) :
    BytesAt m'.dmem (r.off (digitsAt + 4 * j))
      ((List.range 4).map fun t ↦ digit r.digest (4 * j + t)) := by
  intro t ht
  simp only [List.length_map, List.length_range] at ht
  rw [r.off_add, show r.off (digitsAt + 4 * j + t) = r.base + BitVec.ofNat 64 (digitsAt + 4 * j + t) from rfl,
    hm.mem 0 r.base 6608 rfl _ (by simp only [digitsAt]; omega)]
  simp only [memByte, hS, findWrite_loopWrites j t ht, List.getElem_map, List.getElem_range]
  apply congrArg some
  rw [byteOf_digitSym _ (L := .load 0 (digestAt + j) 1) (b := r.digest.getD j 0)
      (load_digest_byte r hD (by have := length_digest r; omega)) ht, digit,
    show (4 * j + t) / 4 = j by omega, show (4 * j + t) % 4 = t by omega]

omit [Labels] in
/-- The executor's environment's registers. -/
theorem env_regs (m : MachineData) (y : XReg) : (r.env m).regs y = (m.regs.getXReg y).toBitVec :=
  rfl

/-- **The writes' bytes are in the `WriteArea`**: a block whose writes are in the spill slots,
the digits' copy and the digits' buffer changes no byte of the frame outside it. -/
theorem sameOutside_area (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64} {S : SState}
    (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hw : inArea S = true) :
    SameOutside m.dmem m'.dmem (WriteArea r) := fun p hp ↦ by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  refine hm.sameOutside hwf p fun ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ hp ?_
  simp only [inArea, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  obtain ⟨hw0, hwr⟩ := hw w hwm
  rcases hr' : w.r with _ | k
  · rw [hr'] at hr
    cases hr
    have ho : ∀ {a : Nat}, a ≤ 6608 → (r.off a).toNat = r.base.toNat + a := fun ha ↦
      r.off_toNat hpre ha
    unfold WriteArea
    rw [Sym.inRange_iff (by rw [ho (a := 16) (by omega)]; omega),
      Sym.inRange_iff (by rw [ho (a := 456) (by omega)]; omega),
      Sym.inRange_iff (by rw [ho (a := copyAt) (by decide)]; unfold copyAt; omega),
      Sym.inRange_iff (by rw [ho (a := digitsAt) (by decide)]; unfold digitsAt; omega),
      ho (a := 16) (by omega), ho (a := 456) (by omega), ho (a := copyAt) (by decide), ho (a := digitsAt) (by decide)]
    simp only [copyAt, digitsAt] at hwr ⊢
    omega
  · rw [hr'] at hr
    simp at hr

/-- **A frame fact the codeword's blocks keep**: bytes outside the `WriteArea`. -/
theorem bytesAt_area (hpre : r.Pre) {m m' : MachineData}
    (hso : SameOutside m.dmem m'.dmem (WriteArea r)) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 6608) (hd : (o + bs.length ≤ 16 ∨ 448 ≤ o) ∧ (o + bs.length ≤ 456 ∨ 464 ≤ o) ∧
      (o + bs.length ≤ copyAt ∨ copyAt + 80 ≤ o) ∧ (o + bs.length ≤ digitsAt ∨ digitsAt + 80 ≤ o))
    (h : BytesAt m.dmem (r.off o) bs) : BytesAt m'.dmem (r.off o) bs := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  refine bytesAt_of_sameOutside h hso fun i hi hW ↦ ?_
  have hoff : ∀ {a : Nat}, a ≤ 6608 → (r.off a).toNat = r.base.toNat + a := fun ha ↦
    r.off_toNat hpre ha
  have hi' : (r.off o + BitVec.ofNat 64 i).toNat = r.base.toNat + o + i := by
    rw [Sym.toNat_add_ofNat _ _ (by rw [hoff (by omega)]; omega), hoff (by omega)]
  unfold WriteArea at hW
  rw [Sym.inRange_iff (by rw [hoff (a := 16) (by omega)]; omega),
    Sym.inRange_iff (by rw [hoff (a := 456) (by omega)]; omega),
    Sym.inRange_iff (by rw [hoff (a := copyAt) (by decide)]; unfold copyAt; omega),
    Sym.inRange_iff (by rw [hoff (a := digitsAt) (by decide)]; unfold digitsAt; omega),
    hoff (a := 16) (by omega), hoff (a := 456) (by omega), hoff (a := copyAt) (by decide), hoff (a := digitsAt) (by decide),
    hi'] at hW
  simp only [copyAt, digitsAt] at hd hW
  omega

end

variable [NativeRustcArm.Host]

/-- **A turn of the loop**: turn `j` writes the digits `4 j .. 4 j + 3` of the digest's byte `j`,
and goes back to the loop's head, or on to `b7` after the last. -/
theorem loop_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {j : Nat}
    (hj : j < 20) (m₀ m : MachineData) (h : AtDigits r m₀ j m) :
    Eventually (step1 NativeRustcArm.Host.exe) (fun st ↦
      st.pc = (if j + 1 = 20 then r.pc b7Offset else r.pc b6Offset) ∧
        AtDigits r m₀ (j + 1) st.data) ⟨m, r.pc b6Offset⟩ := by
  obtain ⟨hF, hso, hD, hX, h8, h19, h23, h27, h24⟩ := h
  have hok := loopOk_all j hj
  rw [loopOk] at hok
  rcases hx : exec b6 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    keptRegs, and_assoc] at hok
  obtain ⟨rfl, hs8, hs19, hs29, hs23, hs27, hs24, hsp, hmem, hnlo, hnhi, harea, hfw⟩ := hok
  have hwf := r.frame_wf hpre hF (fun _ ↦ 0)
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0)
    (known := [(.X8, .lit (4 * j)), (.X19, .ptr 0 ((digestAt + j : Nat) : Int)),
      (.X23, .ptr 0 digitsAt), (.X27, .ptr 0 2856), (.X24, .ptr 0 6144), (.X29, .ptr 0 6512)])
    (labels := []) (bounds := []) (aliases := [])
    ⟨known_lit h8, known_ptr h19, known_ptr h23, known_ptr h27, known_ptr h24, hF.2.1, trivial⟩
    trivial trivial trivial
  refine blk r hp b6_in_code (List.cons_ne_nil _ _) hx hwf hm fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [pc_cond hpc, b6_next]
    by_cases hj1 : j + 1 = 20
    · simp [SBool.eval, hj1]
    · simp only [SBool.eval, hj1, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact labelAt r hp b6_in_code rfl
  have hso' : SameOutside m.dmem st.data.dmem (WriteArea r) :=
    sameOutside_area hpre hm' hwf harea
  have hso2 : SameOutside m₀.dmem st.data.dmem (WriteArea r) := fun p hp' ↦ (hso' p hp').trans (hso p hp')
  have hX' : BytesAt st.data.dmem (r.off digitsAt) (digitsPre r.digest (4 * (j + 1))) := by
    rw [digitsPre_succ]
    refine BytesAt.cat (r.bytesAt_kept hpre hm' hwf (by rw [length_digitsPre]; simp only [digitsAt]; omega) hX
      (by rw [length_digitsPre]; exact noWriteIn_mono hnlo (Nat.zero_le _) (by omega)))
      (digits_turn hm' hj hmem hD) (by rw [length_digitsPre])
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf hsp hs29 hfw, hso2,
    bytesAt_area hpre hso' (by rw [length_digest]; simp only [digestAt]; omega) (by rw [length_digest]; simp only [digestAt, copyAt, digitsAt]; omega) hD,
    hX', ?_, ?_, regIs_ptr hm' hs23, regIs_ptr hm' hs27, regIs_ptr hm' hs24⟩
  · rw [show 4 * (j + 1) = 4 * j + 4 by ring]
    exact regIs_lit hm' hs8
  · rw [show digestAt + (j + 1) = digestAt + j + 1 by ring]
    exact regIs_ptr hm' hs19

/-- **The loop**: from turn `j < 20`, the machine reaches `b7` with the 80 digits at `4456`. -/
theorem loop_run (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) (m₀ : MachineData) :
    ∀ n j, j + n = 20 → 0 < n → ∀ m, AtDigits r m₀ j m →
      Eventually (step1 NativeRustcArm.Host.exe)
        (fun st ↦ st.pc = r.pc b7Offset ∧ AtDigits r m₀ 20 st.data) ⟨m, r.pc b6Offset⟩ := by
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hjn _ m h
    refine Eventually.bind (loop_step r hp hpre (by omega) m₀ m h) fun st ⟨hpc, h'⟩ ↦ ?_
    by_cases hj : j + 1 = 20
    · rw [NativeRustcArm.Sym.ite_pos hj] at hpc
      rw [hj] at h'
      exact .done _ ⟨hpc, h'⟩
    · rw [NativeRustcArm.Sym.ite_neg hj] at hpc
      exact pc_at hpc (ih (j + 1) (by omega) (by omega) st.data h')

end

end NativeRustcArm.XmssVerifyProof.Codeword

module

public import NativeRustcX64.XmssVerify.Codeword.Exec

/-!
# The digits' loop `b7`

`b7` (`.LXmssVerify_3`) runs 40 turns over the digest at `440`: turn `j` stores the digits `2 j`,
`2 j + 1` of `digits` at `2736 + 2 j` (`AtDigits`, `loop_step`), and after the last the machine is
at `b8` with the 80 digits at `2736` (`loop_run`).
-/

namespace NativeRustcX64.XmssVerifyProof.Codeword

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- **At turn `j` of the digits' loop**: the frame, the key and the signature, the digest at
`440`, `be32(e)` at `12`, the leaf index's bytes at `276`, the first `2 j` digits at `2736`; RSI
`2 j`, RDX `4 j`, R15 `P`'s address. -/
def AtDigits [Kraken.Labels] (r : Run) (j : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 440) r.digest ∧
    BytesAt m.dmem (r.off 12) (be32 r.e) ∧ BytesAt m.dmem (r.off 276) (u32Bytes r.e) ∧
    BytesAt m.dmem (r.off 2736) (digitsPre r.digest (2 * j)) ∧
    Run.RegIs m .rsi (BitVec.ofNat 64 (2 * j)) ∧ Run.RegIs m .rdx (BitVec.ofNat 64 (4 * j)) ∧
    Run.RegIs m .r15 (r.off 180)

end

public section

/-- The message digest is 32 bytes. -/
theorem length_digest (r : Run) : r.digest.length = 32 := by
  rw [Run.digest, messageDigest, length_hashBytes]

/-- A loaded byte: its number. -/
theorem ofInt_ofBytes_single (b : UInt8) : BitVec.ofInt 64 (Int.ofBytes [b]) = BitVec.ofNat 64 b.toNat := by
  rw [Sym.ofBytes_natCast, natOfBytes_eq_leNat, BitVec.ofInt_natCast]
  simp [leNat]

/-- **The digest's byte `i`**, loaded from `440 + i`. -/
theorem load_digest_byte [Kraken.Labels] (r : Run) {m : MachineData} (vars : Nat → BitVec 64)
    (ret : BitVec 64) (hD : BytesAt m.dmem (r.off 440) r.digest) {i : Nat} (hi : i < 32) :
    (r.env m vars ret).load 0 (440 + i) 1 = BitVec.ofNat 64 (r.digest.getD i 0).toNat := by
  have hl := BytesAt.slice hD i 1
  rw [Run.off, addr_add_add] at hl
  have hi' : i < r.digest.length := by rw [length_digest]; exact hi
  rw [List.drop_eq_getElem_cons hi', List.take_succ_cons, List.take_zero] at hl
  rw [Env.load_of_bytesAt (n := 1) (bs := [r.digest[i]]) rfl hl, ofInt_ofBytes_single, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

variable [Host]

/-- **A turn of the loop**: turn `j` stores the digits `2 j`, `2 j + 1` and goes back to the
loop's head, or on to `b8` after the last. -/
theorem loop_step (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {j : Nat}
    (hj : j < 40) (m : MachineData) (hA : AtDigits r j m) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = (if j + 1 = 40 then r.pc b8Offset else r.pc b7Offset) ∧
        AtDigits r (j + 1) st.data) ⟨m, r.pc b7Offset⟩ := by
  obtain ⟨hF, ⟨hpk, hsig⟩, hD, h12, h276, hX, hsi, hdx, h15⟩ := hA
  have hok := loopOk_all j hj
  unfold loopOk at hok
  rcases hx : exec b7 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, ssi, sdx, ssp, kp, hfw, c0, c1, n0, n1⟩ := hok
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at kp
  have s15 := kp.2.2.2.2.2
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0)
    (known := [(.rsi, .lit (2 * j)), (.rdx, .lit (4 * j))]) (labels := [])
    (bounds := []) (aliases := []) ⟨known_lit hsi, known_lit hdx, trivial⟩ trivial trivial trivial
  refine blk r hp b7_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st hm' hpc ↦ .done _ ⟨?_, ?_⟩
  · rw [pc_cond hpc, b7_next]
    by_cases hj1 : j + 1 = 40
    · simp [SBool.eval, hj1]
    · simp [SBool.eval, hj1, show j ≠ 39 by omega, labelAt r hp b7_in_code (l := label_3) rfl]
  have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
    r.bytesAt_kept (m := m) (m' := st.data) hpre hm' hwf (o := o) (bs := bs) ho hb hn
  -- The two digits the turn stores.
  have hb := load_digest_byte r (fun _ ↦ 0) 0 hD (i := j / 2) (by omega)
  rw [Nat.add_comm 440] at hb
  have d0 := frame_write_val hm' (o := 2736 + 2 * j) (n := 1) (by rw [Run.frameRegion_eq]; omega) c0
  have d1 := frame_write_val hm' (o := 2737 + 2 * j) (n := 1) (by rw [Run.frameRegion_eq]; omega) c1
  simp only [List.range_one, List.map_cons, List.map_nil] at d0 d1
  rw [byteOf_digS _ _ (by omega) (by rw [Nat.add_comm]; exact hb)] at d0 d1
  have hX' : BytesAt st.data.dmem (r.off 2736) (digitsPre r.digest (2 * (j + 1))) := by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, digitsPre_succ2, show 2 * j / 4 = j / 2 by omega,
      show (2 * j + 1) / 4 = j / 2 by omega, show 6 - 2 * (2 * j % 4) = 6 - 4 * (j % 2) by omega,
      show 6 - 2 * ((2 * j + 1) % 4) = 4 - 4 * (j % 2) by omega]
    refine BytesAt.cat (kept (by rw [length_digitsPre]; omega) hX
      (noWriteIn_mono n0 (by omega) (by rw [length_digitsPre]; omega)))
      (BytesAt.cat (a := [_]) d0 d1 (by rw [List.length_singleton]; omega))
      (by rw [length_digitsPre])
  refine ⟨Run.Frame.of_match r hpre hF hm' hwf ssp hfw,
    ⟨kept (by rw [length_keyMem]; omega) hpk (noWriteIn_mono n0 (by omega) (by rw [length_keyMem]; omega)),
      kept (by rw [length_sigMem r]; omega) hsig
        (noWriteIn_mono n1 (by omega) (by rw [length_sigMem r]; omega))⟩,
    kept (by rw [length_digest]; omega) hD (noWriteIn_mono n0 (by omega) (by rw [length_digest]; omega)),
    kept (by simp [be32, length_u32Bytes]) h12 (noWriteIn_mono n0 (by omega) (by simp [be32, length_u32Bytes]; omega)),
    kept (by simp [length_u32Bytes]) h276 (noWriteIn_mono n0 (by omega) (by simp [length_u32Bytes]; omega)),
    hX', ?_, ?_, regIs_reg hm' s15 h15⟩
  · rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    exact regIs_lit hm' ssi
  · rw [show 4 * (j + 1) = 4 * j + 4 by ring]
    exact regIs_lit hm' sdx

/-- **The loop**: from turn `j` the machine reaches `b8` with the 80 digits at `2736`. -/
theorem loop_run (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) :
    ∀ n j, j + n = 40 → 0 < n → ∀ m, AtDigits r j m →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = r.pc b8Offset ∧ AtDigits r 40 st.data) ⟨m, r.pc b7Offset⟩ := by
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hjn _ m hA
    refine Eventually.bind (loop_step r hp hpre (by omega) m hA) fun st ⟨hpc, hA'⟩ ↦ ?_
    by_cases hj : j + 1 = 40
    · rw [Sym.ite_pos hj] at hpc
      rw [hj] at hA'
      exact .done _ ⟨hpc, hA'⟩
    · rw [Sym.ite_neg hj] at hpc
      exact pc_at hpc (ih (j + 1) (by omega) (by omega) st.data hA')

end

end NativeRustcX64.XmssVerifyProof.Codeword

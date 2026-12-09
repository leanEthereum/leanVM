module

public import NativeRustcX64.XmssVerify.Codeword.Loop

/-!
# Region 3: the codeword

From `b6` with the message digest at `360` (`Run.AtCodeword`): `b6` tests whether the digest is a
codeword (`eval_cwCond` of its lanes as loaded, `lanes_loads`) and returns 0 through `b82` if not;
else `b7` stores the digit sum `147` at `168` and starts the loop, the loop `b8` stores the 72
digits at `2032` (`loop_run`), and `b9` sets the chains' registers, stores the leaf index at
`208`, and jumps to `b12` with `Run.AtChains` of the codeword (`codeword_spec : CodewordSpec`).
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify Codeword

namespace Codeword

public section

/-- A loaded word's value: the little-endian number of its bytes. -/
theorem toNat_ofInt_ofBytes_le {bs : List UInt8} (hn : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = leNat bs := by
  have := Sym.toNat_ofInt_ofBytes bs hn
  rw [Sym.ofBytes_natCast, natOfBytes_eq_leNat] at this ⊢
  exact_mod_cast this

/-- The digest's `n ≤ 8` bytes at `360 + o`, loaded: their number. -/
theorem load_digest [Labels] (r : Run) {m : MachineData} (vars : Nat → BitVec 64)
    (ret : BitVec 64) (hD : BytesAt m.dmem (r.off 360) r.digest) {o n : Nat} (hn : n ≤ 8)
    (ho : o + n ≤ 32) :
    ((r.env m vars ret).load 0 (360 + o) n).toNat = leNat r.digest / 256 ^ o % 256 ^ n := by
  have hl := BytesAt.slice hD o n
  rw [Run.off, addr_add_add] at hl
  rw [Env.load_of_bytesAt (by simp [length_digest]; omega) hl, toNat_ofInt_ofBytes_le (by simp; omega),
    leNat_take, leNat_drop _ (by rw [length_digest]; omega)]

/-- **The digest's lanes** are the words loaded from `360` and `368`, and the 4 bytes at `376`
shifted left by 48. -/
theorem lanes_loads [Labels] (r : Run) {m : MachineData} (vars : Nat → BitVec 64)
    (ret : BitVec 64) (hD : BytesAt m.dmem (r.off 360) r.digest) :
    ∃ a b c, valueLanes r.digest = [a, b, c] ∧
      a.toBitVec = (Sym.load 0 360 8).eval (r.env m vars ret) ∧
      b.toBitVec = (Sym.load 0 368 8).eval (r.env m vars ret) ∧
      (c <<< 48).toBitVec = (Sym.load 0 376 4).eval (r.env m vars ret) <<< 48 := by
  have h0 := load_digest r vars ret hD (o := 0) (n := 8) (by omega) (by omega)
  have h1 := load_digest r vars ret hD (o := 8) (n := 8) (by omega) (by omega)
  have h2 := load_digest r vars ret hD (o := 16) (n := 4) (by omega) (by omega)
  have hb : ∀ k ≤ 24, leNat (((r.digest.take 18 ++ List.replicate 6 0).drop k).take 8) =
      leNat r.digest % 256 ^ 18 / 256 ^ k % 256 ^ 8 := fun k hk ↦ by
    have hl : (r.digest.take 18 ++ List.replicate 6 (0 : UInt8)).length = 24 := by
      simp [length_digest]
    rw [leNat_take, leNat_drop _ (by omega), leNat_append, leNat_take,
      show leNat (List.replicate 6 (0 : UInt8)) = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [UInt64.toNat_toBitVec]
    dsimp only
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', hb (8 * 0) (by omega)]
    show _ = ((r.env m vars ret).load 0 (360 + 0) 8).toNat
    rw [h0]
    norm_num
  · rw [UInt64.toNat_toBitVec]
    dsimp only
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', hb (8 * 1) (by omega)]
    show _ = ((r.env m vars ret).load 0 (360 + 8) 8).toNat
    rw [h1]
    norm_num
    omega
  · rw [UInt64.toNat_toBitVec, UInt64.toNat_shiftLeft]
    dsimp only
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', hb (8 * 2) (by omega), BitVec.toNat_shiftLeft]
    show _ = ((r.env m vars ret).load 0 (360 + 16) 4).toNat <<< 48 % 2 ^ 64
    rw [h2]
    norm_num
    simp only [Nat.shiftLeft_eq]
    omega

variable [Host]

/-- **`b9`**: from the loop's end, the chains' registers, the leaf index at `208`, and the jump
to `b12`, with the digits at `2032`. -/
theorem b9_spec (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {m : MachineData}
    (hA : AtDigits r 36 m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b12Offset ∧
      r.AtChains (digits r.digest) st.data) ⟨m, r.pc b9Offset⟩ := by
  obtain ⟨hF, hI, _, h68, h168, hX, _, _, hbp, h13, h15⟩ := hA
  have hok := b9Ok_eq
  unfold b9Ok at hok
  rcases hx : exec b9 (Run.frameState []) with _ | ⟨S, x'⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, sax, s12, s14, s13, s15, ssp, hfw, c208, n0, n1⟩ := hok
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine blk r hp b9_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st hm' hpc ↦ .done _ ⟨hpc.trans (labelAt r hp b12_in_code (l := label_7) rfl), ?_⟩
  have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
    r.bytesAt_kept (m := m) (m' := st.data) hpre hm' hwf (o := o) (bs := bs) ho hb hn
  rw [digits_eq] at ⊢
  exact ⟨length_digitsPre _ _, Run.Frame.of_match r hpre hF hm' hwf ssp hfw,
    ⟨kept (by rw [r.hpk]; omega) hI.1 (noWriteIn_mono n0 (by omega) (by rw [r.hpk]; omega)),
      kept (by rw [length_sigMem r]; omega) hI.2
        (noWriteIn_mono n1 (by omega) (by rw [length_sigMem r]; omega))⟩,
    ⟨regIs_reg hm' s15 h15,
      kept (by simp [length_u32Bytes]) h168 (noWriteIn_mono n0 (by omega) (by simp [length_u32Bytes])),
      frame_write_word hm' (by rw [Run.frameRegion_eq]; omega) c208 hbp⟩,
    kept (by simp [be32, length_u32Bytes]) h68 (noWriteIn_mono n0 (by omega) (by simp [be32, length_u32Bytes])),
    kept (by rw [length_digitsPre]; omega) hX (noWriteIn_mono n1 (by omega) (by rw [length_digitsPre]; omega)),
    regIs_lit hm' sax, regIs_ptr hm' s12, regIs_reg hm' s13 h13, regIs_label hm' s14⟩

end

end Codeword

public section

variable [Host]

/-- **Region 3, the codeword** (`CodewordSpec`): from `b6` with the message digest at `360`, the
machine returns 0 if the digest is not a codeword, else reaches the chains at `b12` with its
digits at `2032`. -/
theorem codeword_spec : CodewordSpec := by
  intro r hp _ hpre m hA
  obtain ⟨hF, hI, hD, h68, h13, hbp, h15⟩ := hA
  obtain ⟨a, b, c, hL, ha, hb, hc⟩ := lanes_loads r (fun _ ↦ 0) 0 hD
  have hok := headOk_eq
  unfold headOk at hok
  rcases hx : exec b6 (Run.frameState []) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  dsimp only at hok
  rcases hx2 : exec b7 S with _ | ⟨S2, x2⟩
  · rw [hx2] at hok
    simp at hok
  rw [hx2] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, smem, ssp, rfl, smem2, ssp2, sdx, ssi, sbp, s13, s15⟩ := hok
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine blk r hp b6_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  -- `b6`: the test.
  have hc1 := pc_cond hpc1
  rw [eval_cwCond _ _ _ _ ha hb hc, ← hL, b6_next] at hc1
  cases hcw : isCodeword (valueLanes r.digest)
  · rw [hcw] at hc1
    simp only [Bool.not_false, ↓reduceIte] at hc1
    rw [labelAt r hp b82_in_code (l := label_25) rfl] at hc1
    refine pc_at hc1 (Eventually.mono (fail_return r hp hpre st1.data
      (Run.Frame.of_match r hpre hF hm1 hwf ssp (by simp [Run.frameWrites, smem])))
      fun st h ↦ .inl ⟨?_, h⟩)
    simp only [codeword, hcw, Bool.false_eq_true, ↓reduceIte]
  rw [hcw] at hc1
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc1
  -- `b7`: the sum stored, the loop's start.
  refine Sym.exec_at (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) hx2 hwf
    (fun _ h ↦ by cases h) hc1 hm1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [Nat.add_assoc, b7_next] at hpc2
  have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
    r.bytesAt_kept (m := m) (m' := st2.data) hpre hm2 hwf (o := o) (bs := bs) ho hb hn
  have nw : ∀ o n, o + n ≤ 168 ∨ 172 ≤ o → Run.noWriteIn S2 o n = true := fun o n h ↦ by
    simp only [Run.noWriteIn, smem2, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
      Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, true_and]
    omega
  have h168 : BytesAt st2.data.dmem (r.off 168) (u32Bytes 147) := by
    have hw := frame_write_val hm2 (o := 168) (n := 4) (by rw [Run.frameRegion_eq]; omega)
      (v := .un .trunc .W32 sumS) (by rw [smem2]; decide)
    rw [sumS, eval_cwVal _ _ _ _ ha hb hc (by rw [← hL]; exact hcw)] at hw
    exact hw
  have hA0 : AtDigits r 0 st2.data :=
    ⟨Run.Frame.of_match r hpre hF hm2 hwf ssp2 (by simp [Run.frameWrites, smem2]),
      ⟨kept (by rw [r.hpk]; omega) hI.1 (nw _ _ (by rw [r.hpk]; omega)),
        kept (by rw [length_sigMem r]; omega) hI.2 (nw _ _ (by omega))⟩,
      kept (by rw [length_digest]; omega) hD (nw _ _ (by omega)),
      kept (by simp [be32, length_u32Bytes]) h68 (nw _ _ (by simp [be32, length_u32Bytes])),
      h168, fun _ h ↦ by simp [digitsPre] at h, regIs_lit hm2 ssi, regIs_lit hm2 sdx,
      regIs_reg hm2 sbp hbp, regIs_reg hm2 s13 h13, regIs_reg hm2 s15 h15⟩
  -- `b8`: the digits; `b9`: the chains' registers.
  refine pc_at hpc2 (Eventually.bind (loop_run r hp hpre 36 0 rfl (by decide) st2.data hA0)
    fun st3 ⟨hpc3, hA3⟩ ↦ pc_at hpc3 ?_)
  exact Eventually.mono (b9_spec r hp hpre hA3) fun st ⟨hpc, hch⟩ ↦
    .inr ⟨_, by simp only [codeword, hcw, ↓reduceIte], hpc, hch⟩

end

end NativeRustcX64.XmssVerifyProof

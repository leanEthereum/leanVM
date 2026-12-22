module

public import NativeRustcX64.XmssVerify.Codeword.Loop
public import NativeRustc.Digest

/-!
# Region 3: the codeword

From `b6` with the message digest at `440` (`Run.AtCodeword`): `b6` clears RSI and RDX, the loop `b7`
stores the 80 digits at `2736` (`loop_run`), and `b8` sums them (`sum_spec`). `b8` returns 0
through `b80` if the sum is not `160`; else `b9` copies the digits to `72`, sets the chains'
registers, and jumps to `b12` with `Run.AtChains` of the codeword (`codeword_spec : CodewordSpec`).
The frame offsets it touches: the digest at `440` (read), the digits at `2736` (written by `b7`) and
`72` (written by `b9`), the sum `160` as a word at `640` (written by `b8`, read by the leaf), `be32(e)`
at `12` and the leaf index's bytes at `276` (kept), and spill slots below `1104` that no later region
reads.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify Codeword

namespace Codeword

public section

/-- **A byte of a run of bytes**, loaded: its number. -/
theorem load_byte [Labels] (r : Run) {m : MachineData} (vars : Nat → BitVec 64)
    (ret : BitVec 64) {o : Nat} {L : List UInt8} (hL : BytesAt m.dmem (r.off o) L) {i : Nat}
    (hi : i < L.length) :
    (r.env m vars ret).load 0 (o + i) 1 = BitVec.ofNat 64 (L.getD i 0).toNat := by
  have hl := BytesAt.slice hL i 1
  rw [Run.off, addr_add_add] at hl
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero] at hl
  rw [Env.load_of_bytesAt (n := 1) (bs := [L[i]]) rfl hl, ofInt_ofBytes_single,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Bytes from their places**: the list's byte `i` is at the offset `o + i`. -/
theorem bytesAt_of_each {d : DataMem} {a : BitVec 64} {L : List UInt8}
    (h : ∀ i (hi : i < L.length), BytesAt d (a + BitVec.ofNat 64 i) [L[i]]) : BytesAt d a L := by
  intro i hi
  have := h i hi 0 (by simp)
  simpa using this

variable [Host]

/-- **`b8` and `b9`**: from the loop's end, the sum of the digits `160` or the failing return;
else the digits copied to `72`, the chains' registers, and the jump to `b12`. -/
theorem sum_spec (r : Run) (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {m : MachineData}
    (hA : AtDigits r 40 m) :
    Eventually (step1 Host.exe) (fun st ↦
      (codeword r.digest = none ∧ r.Done false st) ∨
        ∃ x, codeword r.digest = some x ∧ st.pc = r.pc b12Offset ∧ r.AtChains x st.data)
      ⟨m, r.pc b8Offset⟩ := by
  obtain ⟨hF, hI, _, h12, h276, hX, _, _, h15⟩ := hA
  replace hX : BytesAt m.dmem (r.off 2736) (digitsPre r.digest 80) := hX
  have hok := sumOk_eq
  unfold sumOk at hok
  rcases hx : exec b8 (Run.frameState []) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  dsimp only at hok
  rcases hr : S.reg .r14 with _ | t
  · rw [hr] at hok
    exact absurd hok Bool.false_ne_true
  rw [hr] at hok
  dsimp only at hok
  rcases hl : sumLeaves t with _ | ks
  · rw [hl] at hok
    simp at hok
  rw [hl] at hok
  dsimp only at hok
  rcases hx2 : exec b9 S with _ | ⟨S', x'⟩
  · rw [hx2] at hok
    simp at hok
  rw [hx2] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc] at hok
  obtain ⟨hperm, rfl, ssp, hfw, c640, rfl, sax, s13, s12, sbp, ssp', kp, hfw', cd, c640', n0, n1, -,
    n3, n4⟩ := hok
  simp only [Codeword.keeps, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at kp
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  have hL : (digitsPre r.digest 80).length = 80 := length_digitsPre _ _
  have hb : ∀ i < 80, ((r.env m (fun _ ↦ 0) 0)).load 0 (2736 + i) 1 =
      BitVec.ofNat 64 ((digitsPre r.digest 80).getD i 0).toNat := fun i hi ↦
    load_byte r (fun _ ↦ 0) 0 hX (by omega)
  have ht := eval_sumTree (r.env m (fun _ ↦ 0) 0) _ hL hl hperm hb
  refine blk r hp b8_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  have hc := pc_cond hpc1
  rw [eval_sumCond _ _ hL ht, b8_next] at hc
  by_cases hs : ((digitsPre r.digest 80).map UInt8.toNat).sum == 160
  · -- The sum is 160: `b9`.
    rw [hs] at hc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    refine pc_at hc (blk r hp b9_in_code (List.cons_ne_nil _ _) hx2 hwf (fun _ h ↦ by cases h) hm1
      fun st hm2 hpc2 ↦ .done _ (.inr ⟨digitsPre r.digest 80, ?_, ?_, ?_⟩))
    · simp [codeword, digits_eq, hs]
    · exact hpc2.trans (labelAt r hp b12_in_code (l := label_7) rfl)
    · have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
        r.bytesAt_kept (m := m) (m' := st.data) hpre hm2 hwf (o := o) (bs := bs) ho hb hn
      refine ⟨hL, Run.Frame.of_match r hpre hF hm2 hwf ssp' hfw',
        ⟨kept (by rw [length_keyMem]; omega) hI.1
            (noWriteIn_mono n1 (by omega) (by rw [length_keyMem]; omega)),
          kept (by rw [length_sigMem r]; omega) hI.2
            (noWriteIn_mono n4 (by omega) (by rw [length_sigMem r]))⟩,
        ⟨?_, kept (by simp [length_u32Bytes]) h276
          (noWriteIn_mono n3 (by omega) (by simp [length_u32Bytes]))⟩,
        kept (by simp [be32, length_u32Bytes]) h12 (noWriteIn_mono n0 (by omega) (by simp [be32, length_u32Bytes])),
        ?_, regIs_lit hm2 sax, regIs_ptr hm2 s13, regIs_label hm2 s12, regIs_label hm2 sbp,
        regIs_reg hm2 kp h15⟩
      · refine frame_write_word hm2 (by rw [Run.frameRegion_eq]; omega) c640' (w := 160) ?_
        rw [ht, (beq_iff_eq.mp hs)]
        rfl
      · refine bytesAt_of_each fun i hi ↦ ?_
        rw [Run.off_add]
        have hi' : i < 80 := by rw [hL] at hi; exact hi
        have hw := frame_write_val hm2 (o := 72 + i) (n := 1) (by rw [Run.frameRegion_eq]; omega)
          (cd i hi')
        simp only [List.range_one, List.map_cons, List.map_nil] at hw
        rw [byteOf_trunc _ _ (hb i hi')] at hw
        convert hw using 3
        simp [List.getD_eq_getElem?_getD, hi]
  · -- Not 160: the failing return.
    have hs' : (((digitsPre r.digest 80).map UInt8.toNat).sum == 160) = false := by simpa using hs
    rw [hs'] at hc
    simp only [Bool.not_false, ↓reduceIte] at hc
    rw [labelAt r hp b80_in_code (l := label_25) rfl] at hc
    refine pc_at hc (Eventually.mono (fail_return r hp hpre st1.data
      (Run.Frame.of_match r hpre hF hm1 hwf ssp hfw)) fun st h ↦ .inl ⟨?_, h⟩)
    simp [codeword, digits_eq, hs']

end

end Codeword

public section

variable [Host]

/-- **Region 3, the codeword** (`CodewordSpec`): from `b6` with the message digest at `440`, the
machine returns 0 if the digits' sum is not `160`, else reaches the chains at `b12` with the digits
at `72`. -/
theorem codeword_spec : CodewordSpec := by
  intro r hp _ hpre m hA
  obtain ⟨hF, hI, hD, h12, h276, h15⟩ := hA
  have hok := b6Ok_eq
  unfold b6Ok at hok
  rcases hx : exec b6 (Run.frameState []) with _ | ⟨S, x⟩
  · rw [hx] at hok
    exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨rfl, smem, ssi, sdx, ssp, kp⟩ := hok
  simp only [Codeword.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at kp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, s15⟩ := kp
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_frame hpre hF (vars := fun _ ↦ 0) (ret := 0) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial
  refine blk r hp b6_in_code (List.cons_ne_nil _ _) hx hwf (fun _ h ↦ by cases h) hm
    fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [b6_next] at hpc1
  have kept := fun {o : Nat} {bs : List UInt8} ho hb hn ↦
    r.bytesAt_kept (m := m) (m' := st1.data) hpre hm1 hwf (o := o) (bs := bs) ho hb hn
  have nw : ∀ o n, Run.noWriteIn S o n = true := fun o n ↦ by
    simp [Run.noWriteIn, smem]
  have hA0 : AtDigits r 0 st1.data :=
    ⟨Run.Frame.of_match r hpre hF hm1 hwf ssp (by simp [Run.frameWrites, smem]),
      ⟨kept (by rw [length_keyMem]; omega) hI.1 (nw _ _),
        kept (by rw [length_sigMem r]; omega) hI.2 (nw _ _)⟩,
      kept (by rw [length_digest]; omega) hD (nw _ _),
      kept (by simp [be32, length_u32Bytes]) h12 (nw _ _),
      kept (by simp [length_u32Bytes]) h276 (nw _ _),
      fun _ h ↦ by simp [digitsPre] at h, regIs_lit hm1 ssi, regIs_lit hm1 sdx,
      regIs_reg hm1 s15 h15⟩
  exact pc_at hpc1 (Eventually.bind (loop_run r hp hpre 40 0 rfl (by native_decide) st1.data hA0)
    fun st3 ⟨hpc3, hA3⟩ ↦ pc_at hpc3 (sum_spec r hp hpre hA3))

end

end NativeRustcX64.XmssVerifyProof

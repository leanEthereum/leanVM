module

public import NativeRustcX64.WotsLeaf.TailSum
public import NativeRustcX64.WotsLeaf.ChainSpec

/-!
# The encoding's tail: the 375 test, the digits, the key's words (x86-64)

`tail_spec`: from `b3` with the digits `digitAt E` of `E` at `1560`, the frame and the entry's
spills, the machine returns 0 (`Run.Done [0]`) if the digits' sum is not 375 (`codeword E = none`),
else reaches `b7` with `Run.AtChains (digits E)`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

public section

theorem ofBitVec_eq_toNat (v : BitVec 64) : UInt64.ofBitVec v = v.toNat.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp [Nat.toUInt64]

theorem eq375 {s : Nat} (hs : s < 2 ^ 64) :
    (BitVec.ofNat 64 s == BitVec.ofNat 64 375) = decide (s = 375) := by
  by_cases h : s = 375
  · subst h; simp
  · have : BitVec.ofNat 64 s ≠ BitVec.ofNat 64 375 := fun h' ↦ by
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show 375 < 2 ^ 64 by native_decide)]
        at this
      exact h this
    simp [h, this]

theorem noWriteIn_mono {S : SState} {o n o' n' : Nat} (h : Run.noWriteIn S o n = true)
    (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Run.noWriteIn S o' n' = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  rcases h w hw with ⟨h0, h3⟩ | h3
  · exact Or.inl ⟨h0, by omega⟩
  · exact Or.inr h3

namespace Run

variable (r : Run) [Labels]

/-- The key's bytes `k .. k + n`, in a state of the frame, are the entry's. -/
theorem key_at (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) (k n : Nat) (hk : k + n ≤ 24) (hn : 0 < n) :
    BytesAt m.dmem (r.keyPtr + BitVec.ofNat 64 k) (bytesOf r.m0.dmem (r.keyPtr + BitVec.ofNat 64 k) n) := by
  have hpre' := hpre
  unfold Run.Pre WotsLeafPre at hpre'
  obtain ⟨-, -, -, -, -, -, mk, wk, -, -, -, -, -, -, ak, -⟩ := hpre'
  change Mapped r.m0.dmem r.keyPtr 24 at mk
  change NoWrap r.keyPtr 24 at wk
  change Apart r.keyPtr 24 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at ak
  have ht : (r.keyPtr + BitVec.ofNat 64 k).toNat = r.keyPtr.toNat + k :=
    Sym.toNat_add_ofNat _ _ (by unfold NoWrap at wk; omega)
  refine r.bytesAt_entry hpre hF.2.2.1 (Hasher.bytesAt_bytesOf (mapped_slice mk k n hk)) ?_ ?_
  · rw [Hasher.length_bytesOf]
    exact (apart_of_sub ak.symm (y := r.keyPtr + BitVec.ofNat 64 k) (n' := n) (by omega)
      (by unfold Apart at ak; omega)).symm
  · rw [Hasher.length_bytesOf]
    unfold NoWrap at wk ⊢
    omega

/-- The key's first byte, in a state of the frame, is the entry's. -/
theorem key_at0 (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) :
    BytesAt m.dmem r.keyPtr (bytesOf r.m0.dmem r.keyPtr 1) := by
  have := r.key_at hpre hF 0 1 (by omega) (by omega)
  simpa using this

end Run


section
variable [Host]

/-- **The encoding's tail**: from `b3` with the digits `digitAt E` at `1560`, the frame and the
entry's spills: the machine returns 0 where the digits' sum is not 375, else reaches `b7` with
`AtChains (digits E)`. -/
theorem tail_spec (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hpre : r.Pre)
    {E : List UInt8} {m : MachineData} (hF : r.Frame m) (hSp : r.Spills m)
    (hd : ∀ t < 40, m.dmem.get? (r.off (1560 + t)) = some (digitAt E t)) :
    Eventually (step1 Host.exe) (fun st ↦ (codeword E = none ∧ r.Done [0] st) ∨
      ∃ x, codeword E = some x ∧ st.pc = r.pc b7Offset ∧ r.AtChains x st.data)
      ⟨m, r.pc b3Offset⟩ := by
  obtain ⟨e, S3, hx3, hek, hsp3, hfw3, hnw216, hb4⟩ := b3_facts
  have hwf := r.enc_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm := r.match_tail hpre hF hSp.1 (fun _ ↦ 0) 0
  refine blk r hp b3_in_code (List.cons_ne_nil _ _) hx3 hwf (fun _ h ↦ by cases h) hm
    fun st hm1 hpc ↦ ?_
  have hval := r.sum_value (m := m) (fun _ ↦ 0) 0 hd hek
  have hF3 : r.Frame st.data := Run.Frame.of_enc_match r hpre hF hm1 hwf hsp3 hfw3
  have h216 : r.WordAt st.data 184 (UInt64.ofBitVec r.outPtr) :=
    r.bytesAt_kept_enc hpre hm1 hwf (o := 184) (by rw [NativeRustc.length_wordBytes]; native_decide)
      hSp.2.1 (by rw [NativeRustc.length_wordBytes]; exact hnw216)
  have hlt : ((digits E).map UInt8.toNat).sum < 2 ^ 64 := by
    rw [← hval]
    exact BitVec.isLt _
  have hx : e.eval (r.encEnv m (fun _ ↦ 0) 0) =
      BitVec.ofNat 64 (((digits E).map UInt8.toNat).sum) := by
    apply BitVec.eq_of_toNat_eq
    rw [hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hl : ∀ n, Sym.eval (r.encEnv m (fun _ ↦ 0) 0) (.lit n) = BitVec.ofNat 64 n := fun _ ↦ rfl
  simp only [Sym.PcOk, SBool.eval, CmpOp.apply, low_W64, hx, hl, eq375 hlt] at hpc
  by_cases hs : ((digits E).map UInt8.toNat).sum = 375
  · -- the test passes: `b4`
    simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    have hcw : codeword E = some (digits E) := by simp [codeword, hs]
    rcases hx4 : exec b4 S3 with _ | ⟨S4, x4⟩
    · rw [b4Ok, hx4] at hb4
      exact absurd hb4 Bool.false_ne_true
    rw [b4Ok, hx4] at hb4
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true, List.mem_range] at hb4
    obtain ⟨hxe, hrax, hrbx, hr12, hr14, hrsp4, hfw4, hdig, h160, h152, h144, n7, n80, n180,
      n192, n224, n352, n528, n1560⟩ := hb4
    subst hxe
    refine pc_at (a := r.pc b4Offset) (by rw [hpc, b3_next]) ?_
    refine blk r hp b4_in_code (List.cons_ne_nil _ _) hx4 hwf (fun _ h ↦ by cases h) hm1
      fun st2 hm2 hpc2 ↦ ?_
    have hF4 : r.Frame st2.data := Run.Frame.of_enc_match r hpre hF hm2 hwf hrsp4 hfw4
    have h0 : (r.encEnv m (fun _ ↦ 0) 0).regions[0]? = some (r.base, frameRegion) := rfl
    have hfr : ∀ n, n ≤ 2416 → n ≤ frameRegion := fun n h ↦ by simpa [frameRegion, frameSize] using h
    have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2408 →
        Run.noWriteIn S4 o bs.length = true → BytesAt m.dmem (r.off o) bs →
        BytesAt st2.data.dmem (r.off o) bs := fun ho hn h ↦
      r.bytesAt_kept_enc hpre hm2 hwf ho h hn
    have hlay : [r.key.layer.toUInt8] = bytesOf r.m0.dmem r.keyPtr 1 :=
      layer_byte (by simp [Hasher.length_bytesOf])
    refine .done _ (Or.inr ⟨digits E, hcw, (hpc2.trans ((hp.label label_4_at).trans (by
      rw [show label_4Offset = b7Offset by native_decide]; rfl))), length_digits E, fun b hb ↦ ?_, hF4,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
    · rw [digits_eq_map] at hb
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hb
      have := digitAt_lt E t
      omega
    · intro i hi
      rw [length_digits] at hi
      have hb := bytesAt_write_tz hm2 h0 (o := 8 + i) (n := 1) (hfr _ (by omega)) (w := .W8) rfl
        (by native_decide) (r' := 0) (o' := 1560 + i) (hdig i hi) (bs := [digitAt E i]) rfl (by native_decide)
        (by
          intro j hj
          obtain rfl : j = 0 := by simpa using hj
          simpa [Run.off] using hd i hi)
      have := hb 0 (by simp)
      rw [Run.off_add]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      rw [show (digits E)[i] = digitAt E i by simp [digits_eq_map]]
      exact this
    · have := keep (o := 352) (by rw [NativeRustc.length_wordBytes]; native_decide)
        (by rw [NativeRustc.length_wordBytes]; exact n352) hSp.2.2.2.1
      rwa [ofBitVec_eq_toNat] at this
    · have := keep (o := 184) (by rw [NativeRustc.length_wordBytes]; native_decide)
        (by rw [NativeRustc.length_wordBytes]; exact noWriteIn_mono n180 (by omega) (by omega))
        hSp.2.1
      rwa [ofBitVec_eq_toNat] at this
    · have := keep (o := 192) (by rw [NativeRustc.length_wordBytes]; native_decide)
        (by rw [NativeRustc.length_wordBytes]; exact n192) hSp.2.2.1
      rwa [ofBitVec_eq_toNat] at this
    · exact keep (o := 7) (by simp) (by simpa using n7) hSp.2.2.2.2.1
    · rw [hlay]
      exact bytesAt_write_tz hm2 h0 (o := 160) (n := 1) (hfr _ (by native_decide)) (w := .W8) rfl
        (by native_decide) (r' := 5) (o' := 0) h160 (bs := bytesOf r.m0.dmem r.keyPtr 1)
        (by simp [Hasher.length_bytesOf]) (by native_decide) (bytesAt_add_zero (r.key_at0 hpre hF))
    · have hb := frame_write_val hm2 h0 (o := 144) (n := 4) (hfr _ (by native_decide))
        (v := .un .trunc .W32 (.un .bswap .W32 (.load 5 16 4))) h144
      rwa [show (List.range 4).map (byteOf ((Sym.un .trunc .W32 (.un .bswap .W32 (.load 5 16 4))).eval
        (r.encEnv m (fun _ ↦ 0) 0))) = be32 r.key.leaf from
        bytes_bswap_load32 (bs := bytesOf r.m0.dmem (r.keyPtr + 16) 4)
          (by simp [Hasher.length_bytesOf]) (r.key_at hpre hF 16 4 (by omega) (by omega))] at hb
    · exact keep (o := 180) (by simp [length_be32]) (by
        simpa [length_be32] using noWriteIn_mono n180 (o' := 180) (n' := 4) (by omega) (by omega))
        hSp.2.2.2.2.2.2
    · have hb := frame_write_val hm2 h0 (o := 152) (n := 8) (hfr _ (by native_decide))
        (v := .un .bswap .W64 (.load 5 8 8)) h152
      rwa [show (List.range 8).map (byteOf ((Sym.un .bswap .W64 (.load 5 8 8)).eval
        (r.encEnv m (fun _ ↦ 0) 0))) = be64 r.key.tree from
        bytes_bswap_load64 (bs := bytesOf r.m0.dmem (r.keyPtr + 8) 8)
          (by simp [Hasher.length_bytesOf]) (r.key_at hpre hF 8 8 (by omega) (by omega))] at hb
    · exact keep (o := 224) (by simp [length_be64]) (by simpa [length_be64] using n224)
        hSp.2.2.2.2.2.1
    · exact regIs_lit hm2 hrax
    · exact regIs_label hm2 hrbx
    · exact regIs_label hm2 hr12
    · exact regIs_ptr hm2 hr14
  · -- no codeword: `b39`
    simp only [hs, decide_false, Bool.not_false, ↓reduceIte] at hpc
    have hnone : codeword E = none := by simp [codeword, hs]
    refine pc_at (a := r.pc b39Offset) (by rw [hpc]; exact (hp.label label_24_at).trans (by
      rw [show label_24Offset = b39Offset by native_decide]; rfl)) ?_
    exact Eventually.mono (none_exit r hp hpre hF3 h216) fun st' h ↦ Or.inl ⟨hnone, h⟩

end

end

end NativeRustcX64.WotsLeafProof

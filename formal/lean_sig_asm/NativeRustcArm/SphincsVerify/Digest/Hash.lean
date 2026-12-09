module

public import NativeRustcArm.SphincsVerify.Digest.Build
public import NativeRustc.Digest18

/-!
# `H_msg`'s two hashes: `b37` to `b42`

The hasher at `10520` is cleared (`b37`), absorbs the 132 input bytes (`b38`), finalizes to `22544`
(`b39`, the first digest `d1`), absorbs the byte `1` read from rustc's data (`b40`) and finalizes to
`21248` (`b41`, the second digest `d2`); `b42` copies `d2`'s first 7 bytes to `22576`, so that the 39
digest bytes are at `22544` (`Digested`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- The first digest. -/
def _root_.NativeRustcArm.SphincsVerifyProof.Run.d1 (r : Run) : List UInt8 := Keccak.hashBytes r.dInput

/-- The second digest. -/
def _root_.NativeRustcArm.SphincsVerifyProof.Run.d2 (r : Run) : List UInt8 := Keccak.hashBytes (r.dInput ++ [1])

/-- **After `b41`**: what the digest keeps, X20, the first digest at `22544`, the second at `21248`. -/
def Hashed (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X20 (r.off 22544) ∧ BytesAt m.dmem (r.off 22544) r.d1 ∧
    BytesAt m.dmem (r.off 21248) r.d2

/-- **After `b42`**: the 39 digest bytes at `22544`, the loop's registers. -/
def Digested (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X20 (r.off 22544) ∧ Run.RegIs m .X21 (r.off 22544) ∧
    Run.RegIs m .X8 (BitVec.ofNat 64 0) ∧ Run.RegIs m .X9 (r.off 10520) ∧
    Run.RegIs m .X10 (BitVec.ofNat 64 6) ∧
    BytesAt m.dmem (r.off 22544) (r.dg.take 39)

end

public section

theorem Run.length_d1 (r : Run) : r.d1.length = 32 := NativeRustc.length_hashBytes _

theorem Run.length_d2 (r : Run) : r.d2.length = 32 := NativeRustc.length_hashBytes _

theorem Run.dg_eq (r : Run) : r.dg = r.d1 ++ r.d2 := rfl

section
variable {r : Run}

theorem _root_.NativeRustcArm.SphincsVerifyProof.HasherAt.keepB {S : SState} {m m₁ : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) (hkb : KB r S m m₁) (ha : a + 344 ≤ 25776)
    (hn : Run.noWriteIn S a 344 = true) : HasherAt r m₁ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hkb a b (by omega) (by rw [hl]; exact hn) hb, hh⟩

theorem _root_.NativeRustcArm.SphincsVerifyProof.HasherAt.keepC {m₁ m₂ : MachineData} {a a' n : Nat} {x : List UInt8}
    (h : HasherAt r m₁ a x) (hkc : KC r m₁ m₂ a' n) (ha : a + 344 ≤ 25776)
    (hd : a + 344 ≤ a' ∨ a' + n ≤ a) : HasherAt r m₂ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hkc a b (by omega) (by omega) hb, hh⟩

end

variable [NativeRustcArm.Host]

/-- **`Hasher::update(a, label, 1)`** after a block, the byte at `oneLabel` in rustc's data. -/
theorem Run.updateCallL (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt Sphincs.SphincsVerify.code j) (hj : j + ds.length = j')
    {k : List (XReg × Sym)} {S' : SState}
    (hx : exec ds (frameS k) = some (S', .call NativeRustcArm.Common.Update.entryLabel))
    (hok : keepOKD S' = true) {m : MachineData} (hK : KeepD r m) (hk : KnownOK r m k) {a : Nat}
    (h0 : S'.reg .X0 = some (.ptr 0 a)) (h1 : S'.reg .X1 = some (.label oneLabel))
    (h2 : S'.reg .X2 = some (.lit 1)) (ha : Scratch a 344) {x : List UInt8}
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m) S' m₁ → KeepD r m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        AfterD r m₁ a 344 j' (fun m₂ ↦ HasherAt r m₂ a (x ++ [1])) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc j⟩ := by
  unfold Scratch at ha
  refine Run.frameCallD r hp hpre hb hj hx hok hK hk hc.2.2.1 fun m₁ hm₁ hK₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 : m₁.regs.X1.toBitVec = (Labels.label oneLabel).toBitVec := by
    have := hm₁.regs .X1 _ h1
    rw [← getXReg_X1]
    exact this
  have r2 := x2_lit hm₁ h2 (by omega)
  obtain ⟨hH, hc'⟩ := h m₁ hm₁ hK₁ hkb
  have hone := r.oneData hpre hK₁.1
  obtain ⟨_, _, _, _, _, _, hw, hA, _⟩ := id hpre
  have hN : updateStack ≤ calleeStack := by decide
  refine ⟨?_, fun m₂ hQ ↦ ?_⟩
  · simp only [UpdatePre]
    rw [r2, ← getXReg_X0 m₁, r0, r1]
    obtain ⟨m1, w1⟩ := r.frame_mapped hpre hK₁.1 (a := a) (n := 344) (by omega)
    exact ⟨r.stackOk hpre hK₁.1 hN, r.rcAt hpre hK₁.1 hN, hH.holds_some, m1, w1,
      mapped_of_bytesAt hone, hw, r.apart_off_ext hpre (by omega) hA,
      r.apart_off_below hpre hK₁.1 (by omega) hN, r.apart_below hpre hK₁.1 hN hA,
      r.apart_rc hpre (by omega)⟩
  · simp only [UpdatePost] at hQ
    rw [r2, ← getXReg_X0 m₁, r0, r1] at hQ
    obtain ⟨-, hA', hout, hS⟩ := hQ
    have hF₂ := r.frame_of_call hpre hK₁.1 hS (by omega) hN hout
    have hA'' := hA' x hH.holds
    have hb1 : bytesOf m₁.dmem (Labels.label oneLabel).toBitVec 1 = [1] := bytesOf_of_bytesAt hone
    rw [hb1] at hA''
    exact hc' m₂ (hK₁.of_call hpre hS ⟨ha.1, ha.2⟩ hN hout) hS
      (kc_of_call hpre hK₁.1 (by omega) hN hout)
      ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF₂ (by omega)).1, hA''⟩

omit [NativeRustcArm.Host] in
theorem Run.dg_take (r : Run) : r.dg.take 39 = r.d1 ++ r.d2.take 7 := by
  rw [Run.dg_eq, List.take_append, List.take_of_length_le (by rw [Run.length_d1] ; omega),
    Run.length_d1]

omit [NativeRustcArm.Host] in
theorem Run.bytesAt_d2_take {r : Run} {m : MachineData} {a : BitVec 64}
    (h : BytesAt m.dmem a r.d2) : BytesAt m.dmem a (r.d2.take 7) := by
  rw [← List.take_append_drop 7 r.d2] at h
  exact bytesAt_append_left h

/-- **`b37` to `b41`**: `H_msg`'s two digests. -/
theorem hash_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hB : Built r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b42Offset ∧ Hashed r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b37Offset⟩ := by
  obtain ⟨hK, h20, hIn⟩ := hB
  have lin := Run.length_dInput r
  -- b37: the hasher cleared
  refine Run.memsetCallD r hp hpre hc Sphincs.SphincsVerify.b37_in_code
    (j' := Sphincs.SphincsVerify.b38Offset) (by decide) run_b37 (by decide) hK (knownOK_nil m)
    (a := 10520) (n := 344) rfl rfl rfl ⟨by decide, by decide⟩
    fun m₁ hm₁ hK₁ hkb₁ m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_
  have g20 := regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h20)
  have gIn : BytesAt m₂.dmem (r.off 23840) r.dInput :=
    hkc₂ 23840 _ (by omega) (by omega) (hkb₁ 23840 _ (by omega) (by rw [lin]; decide) hIn)
  have gH : HasherAt r m₂ 10520 [] := ⟨_, hB₂, Keccak.holds_new⟩
  -- b38: the input absorbed
  refine Run.updateCallD r hp hpre hc Sphincs.SphincsVerify.b38_in_code
    (j' := Sphincs.SphincsVerify.b39Offset) (by decide) run_b38 (by decide) hK₂ (knownOK_nil m₂)
    (a := 10520) (b := 23840) (n := 132) rfl rfl rfl ⟨by decide, by decide⟩ (by decide)
    (by decide) (bs := r.dInput) lin fun m₃ hm₃ hK₃ hkb₃ ↦
      ⟨gH.keepB hkb₃ (by decide) (by decide), hkb₃ 23840 _ (by omega) (by rw [lin]; decide) gIn,
        fun m₄ hK₄ hS₄ hkc₄ hH₄ ↦ ?_⟩
  have g20 := regIs_of_saved hS₄ rfl (regIs_keep hm₃ rfl g20)
  have hH₄' : HasherAt r m₄ 10520 r.dInput := by simpa using hH₄
  -- b39: the first digest
  refine Run.finalizeCallD r hp hpre hc Sphincs.SphincsVerify.b39_in_code
    (j' := Sphincs.SphincsVerify.b40Offset) (by decide) run_b39 (by decide) hK₄ (knownOK_nil m₄)
    (o := 22544) (a := 10520) rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide)
    (x := r.dInput) fun m₅ hm₅ hK₅ hkb₅ ↦
      ⟨hH₄'.keepB hkb₅ (by decide) (by decide), fun m₆ hK₆ hS₆ hkc₆ hD₆ ↦ ?_⟩
  have g20 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g20)
  have hD₆' : BytesAt m₆.dmem (r.off 22544) r.d1 := by simpa [Run.d1] using hD₆
  have gH₆ := (hH₄'.keepB hkb₅ (by decide) (by decide)).keepC hkc₆ (by decide) (by decide)
  -- b40: the byte `1`
  refine Run.updateCallL r hp hpre hc Sphincs.SphincsVerify.b40_in_code
    (j' := Sphincs.SphincsVerify.b41Offset) (by decide) run_b40 (by decide) hK₆ (knownOK_nil m₆)
    (a := 10520) rfl rfl rfl ⟨by decide, by decide⟩ (x := r.dInput) fun m₇ hm₇ hK₇ hkb₇ ↦
      ⟨gH₆.keepB hkb₇ (by decide) (by decide), fun m₈ hK₈ hS₈ hkc₈ hH₈ ↦ ?_⟩
  have g20 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g20)
  have gD := hkc₈ 22544 _ (by rw [Run.length_d1]; omega) (by rw [Run.length_d1]; omega)
    (hkb₇ 22544 _ (by rw [Run.length_d1]; omega) (by rw [Run.length_d1]; decide) hD₆')
  -- b41: the second digest
  refine Run.finalizeCallD r hp hpre hc Sphincs.SphincsVerify.b41_in_code
    (j' := Sphincs.SphincsVerify.b42Offset) (by decide) run_b41 (by decide) hK₈ (knownOK_nil m₈)
    (o := 21248) (a := 10520) rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide)
    (x := r.dInput ++ [1]) fun m₉ hm₉ hK₉ hkb₉ ↦
      ⟨hH₈.keepB hkb₉ (by decide) (by decide), fun m₁₀ hK₁₀ hS₁₀ hkc₁₀ hD₁₀ ↦ .done _ ⟨rfl, hK₁₀, ?_,
        ?_, by simpa [Run.d2] using hD₁₀⟩⟩
  · exact regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g20)
  · exact hkc₁₀ 22544 _ (by rw [Run.length_d1]; omega) (by rw [Run.length_d1]; omega)
      (hkb₉ 22544 _ (by rw [Run.length_d1]; omega) (by rw [Run.length_d1]; decide) gD)

/-- **`b42`**: the second digest's first 7 bytes follow the first, the loop's registers. -/
theorem join_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hH : Hashed r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b43Offset ∧ Digested r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b42Offset⟩ := by
  obtain ⟨hK, h20, hD1, hD2⟩ := hH
  refine Run.frameFallD r hp hpre Sphincs.SphincsVerify.b42_in_code
    (j' := Sphincs.SphincsVerify.b43Offset) (by decide) (by decide) run_b42 (by decide) hK
    (knownOK_nil m) fun m₁ hm₁ hK₁ hkb ↦ .done _ ⟨rfl, hK₁, regIs_keep hm₁ rfl h20,
      regIs_ptr hm₁ (y := .X21) (o := 22544) rfl, regIs_lit hm₁ (y := .X8) (c := 0) rfl,
      regIs_ptr hm₁ (y := .X9) (o := 10520) rfl, regIs_lit hm₁ (y := .X10) (c := 6) rfl, ?_⟩
  have c1 := hkb 22544 _ (by rw [Run.length_d1]; omega) (by rw [Run.length_d1]; decide) hD1
  have c2 : BytesAt m₁.dmem (r.off 22576) (r.d2.take 7) :=
    copy hm₁ (r := 0) (r' := 0) (o := 22576) (o' := 21248) (n := 7) rfl (by omega) (by decide)
      (by rw [List.length_take, Run.length_d2]; rfl) (Run.bytesAt_d2_take hD2)
  rw [Run.dg_take]
  exact bytesAt_cat c1 c2 (by rw [Run.length_d1])

end

end NativeRustcArm.SphincsVerifyProof.Digest

module

public import NativeRustcX64.SphincsVerify.Digest.Build

/-!
# `H_msg`'s two hashes (x86-64)

From `Built` at `b35`: the hasher at `3272` is cleared (`b35`), updated with the input (`b36`),
finalized to `680` (`b37`), updated with the byte `1` (`b38`) and finalized to `1976` (`b39`). `b40`
copies the second digest's first 7 bytes to `712`: at `b41` the 39 bytes `hDigest` are at `680`
(`Hashed`), `RBX` is hasher A (`3272`) and `R15` is `0`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `H_msg`'s hash `i`: Keccak-256 of the input, then of the input and the byte `1`. -/
def hDigest (r : Run) : List UInt8 :=
  Keccak.hashBytes (hIn r) ++ (Keccak.hashBytes (hIn r ++ [1])).take 7

/-- After `memset` of hasher A (`b36`): the input still at `10112`. -/
def Cleared (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ Run.RegIs m .rbx (r.off 3272) ∧ Run.RegIs m .r14 (r.off 10112) ∧
    Run.RegIs m .r15 0 ∧ HasherAt r m 3272 [] ∧ BytesAt m.dmem (r.off 10112) (hIn r)

/-- The hasher at `3272` with `x` absorbed, `RBX` its address, `R15` zero. -/
def Absorbed (r : Run) [Labels] (x : List UInt8) (m : MachineData) : Prop :=
  Keep r m ∧ Run.RegIs m .rbx (r.off 3272) ∧ Run.RegIs m .r15 0 ∧ HasherAt r m 3272 x

/-- At `b38`: the first digest at `680` too. -/
def Hashed0 (r : Run) [Labels] (m : MachineData) : Prop :=
  Absorbed r (hIn r) m ∧ BytesAt m.dmem (r.off 680) (Keccak.hashBytes (hIn r))

/-- At `b40`: both digests. -/
def Hashed1 (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ Run.RegIs m .rbx (r.off 3272) ∧ Run.RegIs m .r15 0 ∧
    BytesAt m.dmem (r.off 680) (Keccak.hashBytes (hIn r)) ∧
    BytesAt m.dmem (r.off 1976) (Keccak.hashBytes (hIn r ++ [1]))

/-- At `b41`: the 39 bytes of the digest at `680`. -/
def Hashed (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ Run.RegIs m .rbx (r.off 3272) ∧ Run.RegIs m .r15 0 ∧
    BytesAt m.dmem (r.off 680) (hDigest r)

end

public section

theorem length_hash (x : List UInt8) : (Keccak.hashBytes x).length = 32 := by
  simp [Keccak.hashBytes, digestBytes, wordBytes, List.length_flatMap]

variable [Host]

/-- **`b35`**: hasher A cleared. -/
theorem clear_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hB : Built r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b36Offset ∧ Cleared r st.data)
      ⟨m, r.pc b35Offset⟩ := by
  obtain ⟨hK, h14, hX⟩ := hB
  have hl := length_hIn r
  refine Run.memsetCall r hp hpre hc b35_in_code (j' := b36Offset) (by decide) run_b35 (by decide) (by decide)
    (a := 3272) (n := 344) hK (knownOK_ptr h14 (knownOK_nil m _)) rfl rfl rfl (by unfold Scratch; omega)
    fun m₁ hm₁ hkb₁ m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_
  exact .done _ ⟨rfl, hK₂, regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .rbx) (o := 3272) rfl),
    regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .r14) (o := 10112) rfl),
    regIs_of_saved hS₂ rfl (by simpa using regIs_lit hm₁ (y := .r15) (c := 0) rfl),
    ⟨_, hB₂, Keccak.holds_new⟩,
    hkc₂ 10112 _ (by omega) (by omega)
      (hkb₁ 10112 _ (by omega) (by rw [hl]; decide) hX)⟩


/-- **`b36`**: hasher A absorbs the input. -/
theorem absorb_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hC : Cleared r m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc b37Offset ∧ Absorbed r (hIn r) st.data) ⟨m, r.pc b36Offset⟩ := by
  obtain ⟨hK, hbx, h14, h15, hH, hX⟩ := hC
  have hl := length_hIn r
  refine Run.updateCall r hp hpre hc b36_in_code (j' := b37Offset) (by decide) run_b36 (by decide) (by decide)
    (a := 3272) (b := 10112) (n := 132) hK (knownOK_ptr hbx (knownOK_ptr h14 (knownOK_nil m _)))
    rfl rfl rfl (by unfold Scratch; omega) (by omega) (by omega) hl
    fun m₁ hm₁ hkb₁ ↦ ⟨hH.keepB hkb₁ (by omega) (by decide), hkb₁ 10112 _ (by omega)
      (by rw [hl]; decide) hX, fun m₂ hK₂ hS₂ hkc₂ hH₂ ↦ ?_⟩
  exact .done _ ⟨rfl, hK₂, regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .rbx) (o := 3272) rfl),
    regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h15), by simpa using hH₂⟩

/-- **`b37`**: the first digest at `680`. -/
theorem hash0_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hA : Absorbed r (hIn r) m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b38Offset ∧ Hashed0 r st.data)
      ⟨m, r.pc b37Offset⟩ := by
  obtain ⟨hK, hbx, h15, hH⟩ := hA
  refine Run.finalizeCall r hp hpre hc b37_in_code (j' := b38Offset) (by decide) run_b37 (by decide) (by decide)
    (o := 680) (a := 3272) hK (knownOK_ptr hbx (knownOK_nil m _)) rfl rfl
    (by unfold Scratch; omega) (by omega) (by omega)
    fun m₁ hm₁ hkb₁ ↦ ⟨hH.keepB hkb₁ (by omega) (by decide), fun m₂ hK₂ hS₂ hkc₂ hD₂ ↦ ?_⟩
  exact .done _ ⟨rfl, ⟨hK₂, regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .rbx) (o := 3272) rfl),
    regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h15),
    (hH.keepB hkb₁ (by omega) (by decide)).keepC hkc₂ (by omega) (by omega)⟩, hD₂⟩

/-- **`b38`**: hasher A absorbs the byte `1`. -/
theorem one_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hA : Hashed0 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b39Offset ∧
      Absorbed r (hIn r ++ [1]) st.data ∧ BytesAt st.data.dmem (r.off 680) (Keccak.hashBytes (hIn r)))
      ⟨m, r.pc b38Offset⟩ := by
  obtain ⟨⟨hK, hbx, h15, hH⟩, hD⟩ := hA
  have hdl := length_hash (hIn r)
  refine Run.updateCallOne r hp hpre hc b38_in_code (j' := b39Offset) (by decide) run_b38 (by decide) (by decide)
    (a := 3272) hK (knownOK_ptr hbx (knownOK_nil m _)) rfl rfl rfl (by unfold Scratch; omega)
    fun m₁ hm₁ hkb₁ ↦ ⟨hH.keepB hkb₁ (by omega) (by decide), fun m₂ hK₂ hS₂ hkc₂ hH₂ ↦ ?_⟩
  exact .done _ ⟨rfl, ⟨hK₂, regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .rbx) (o := 3272) rfl),
    regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h15), hH₂⟩,
    hkc₂ 680 _ (by omega) (by omega) (hkb₁ 680 _ (by omega) (by rw [hdl]; decide) hD)⟩

/-- **`b39`**: the second digest at `1976`. -/
theorem hash1_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData}
    (hA : Absorbed r (hIn r ++ [1]) m ∧ BytesAt m.dmem (r.off 680) (Keccak.hashBytes (hIn r))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b40Offset ∧ Hashed1 r st.data)
      ⟨m, r.pc b39Offset⟩ := by
  obtain ⟨⟨hK, hbx, h15, hH⟩, hD⟩ := hA
  have hdl := length_hash (hIn r)
  refine Run.finalizeCall r hp hpre hc b39_in_code (j' := b40Offset) (by decide) run_b39 (by decide) (by decide)
    (o := 1976) (a := 3272) hK (knownOK_ptr hbx (knownOK_nil m _)) rfl rfl
    (by unfold Scratch; omega) (by omega) (by omega)
    fun m₁ hm₁ hkb₁ ↦ ⟨hH.keepB hkb₁ (by omega) (by decide), fun m₂ hK₂ hS₂ hkc₂ hD₂ ↦ ?_⟩
  exact .done _ ⟨rfl, hK₂, regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .rbx) (o := 3272) rfl),
    regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h15),
    hkc₂ 680 _ (by omega) (by omega) (hkb₁ 680 _ (by omega) (by rw [hdl]; decide) hD), hD₂⟩

/-- **`b40`**: the second digest's first 7 bytes copied to `712`. -/
theorem tail_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hA : Hashed1 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b41Offset ∧ Hashed r st.data)
      ⟨m, r.pc b40Offset⟩ := by
  obtain ⟨hK, hbx, h15, hD1, hD2⟩ := hA
  have hdl := length_hash (hIn r)
  have hd2 := length_hash (hIn r ++ [1])
  refine Run.frameFall r hp hpre b40_in_code (j' := b41Offset) (by decide) (by decide) run_b40
    (by decide) rfl hK (knownOK_nil m _) fun m₁ hm₁ hK₁ hkb₁ ↦ ?_
  have hc7 : BytesAt m₁.dmem (r.off 712) ((Keccak.hashBytes (hIn r ++ [1])).take 7) :=
    copy hm₁ (r := 0) (o := 712) (r' := 0) (o' := 1976) (n := 7) rfl (by decide) (by decide)
      (by simp [hd2]) (by exact bytesAt_take hD2 7)
  exact .done _ ⟨rfl, hK₁, regIs_keep hm₁ rfl hbx, regIs_keep hm₁ rfl h15,
    bytesAt_cat (hkb₁ 680 _ (by omega) (by rw [hdl]; decide) hD1) hdl rfl hc7⟩

end

end NativeRustcX64.SphincsVerifyProof.Digest

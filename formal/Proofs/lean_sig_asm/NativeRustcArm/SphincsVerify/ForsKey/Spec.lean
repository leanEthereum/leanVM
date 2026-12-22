module

public import NativeRustcArm.SphincsVerify.ForsKey.Exec
public import NativeRustcArm.SphincsVerify.ForsKey.Idx
public import NativeRustcArm.SphincsVerify.Fors.Arith
public import NativeRustcArm.SphincsVerify.Fors.Idx
public import NativeRustcArm.SphincsVerify.Sem
public import NativeRustcArm.SphincsVerify.Rev

/-!
# Region 3b, the FORS key: `ForsKeySpec`

From `b65` to `b71`: a `memcpy` of the 17 roots from `16056` to `15256`, the address of type `4`
(the tree's big-endian word, the key pair) at `13656`, a `memset` of hasher A, `update` of
`PK.seed`, of the 22 address bytes and of the 340 root bytes of the copy, `finalize` into `signed`
(`16056`): `th seed ADRS roots` is `r.forsPk`.
-/

namespace NativeRustcArm.SphincsVerifyProof.ForsKey

open NativeRustc NativeRustc.Sphincs NativeRustc.Keccak NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- The 17 roots' bytes. -/
def rootsBytes (r : Run) : List UInt8 := ((List.range 17).map r.forsRoot).flatten

/-- The FORS key's address: type `4` on the first layer's key. -/
def keyAdrs (r : Run) : List UInt8 := (r.key 0).adrs 4 0 0

end

public section

theorem length_forsRoot (r : Run) (c : Nat) : (r.forsRoot c).length = 20 := by
  unfold Run.forsRoot NativeRustc.Keccak.pathFold
  exact Run.foldl_th_length _ (fun c z ↦ by simp [forsNode, Run.th_length_20]) _ _
    (by simp [forsLeaf, Run.th_length_20])

theorem length_rootsBytes (r : Run) : (rootsBytes r).length = 340 := by
  rw [rootsBytes, length_flatten_uniform' (n := 20) _ (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact length_forsRoot r i), List.length_map, List.length_range]

theorem keyAdrs_eq (r : Run) : keyAdrs r = [0] ++ (be64 r.tree0 ++ ([4] ++
    (be32 r.leaf0.toUInt32 ++ (be32 0 ++ be32 0)))) := by
  rw [keyAdrs, OtsKey.adrs, adrs, Run.key0_tree, Run.key0_leaf]
  rfl

theorem length_keyAdrs (r : Run) : (keyAdrs r).length = 22 := by
  rw [keyAdrs_eq]
  simp [be32, be64]

theorem forsPk_eq (r : Run) :
    r.forsPk = (Keccak.hashBytes (r.seed ++ keyAdrs r ++ rootsBytes r)).take 20 := by
  rfl

/-- The 4 low bytes of a word. -/
theorem bytes_low4 (x : BitVec 64) :
    (List.range 4).map (byteOf x) = (wordBytes (UInt64.ofBitVec x)).take 4 := by
  rw [← bytes_word, ← List.map_take, List.take_range]
  rfl

/-- The leaf byte shifted by `24`: its low four bytes are the big-endian word. -/
theorem low4_leaf (r : Run) :
    (wordBytes (r.leaf0 <<< 24)).take 4 = be32 r.leaf0.toUInt32 := by
  have h := r.leaf0_lt_byte
  have := bytes_kp r.leaf0 h
  rw [← this, bytes_low4]

theorem hasherAt_keepB {r : Run} {S : SState} {m m₁ : MachineData} (hk : KB r S m m₁) {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 16960)
    (hn : Run.noWriteIn S a 344 = true) : HasherAt r m₁ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by rw [hl]; exact hn) hb, hh⟩

theorem hasherAt_keepC {r : Run} {m₁ m₂ : MachineData} {a' n : Nat} (hk : KC r m₁ m₂ a' n)
    {a : Nat} {x : List UInt8} (h : HasherAt r m₁ a x) (ha : a + 344 ≤ 16960)
    (hd : a + 344 ≤ a' ∨ a' + n ≤ a) : HasherAt r m₂ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by omega) hb, hh⟩

section
variable [Labels] {r : Run} {m m₁ : MachineData} {S : SState}

/-- A register's 8 bytes stored. -/
theorem bytesAt_reg8 (hm : Match (r.env m) S m₁) {o : Nat} {y : XReg} (ho : o + 8 ≤ 16960)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg y, i)) :
    BytesAt m₁.dmem (r.off o) (wordBytes (m.regs.getXReg y)) := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := r.base) (sz := 16960) rfl ho hw
  rwa [bytes_word] at this

/-- A register's 4 low bytes stored. -/
theorem bytesAt_reg4 (hm : Match (r.env m) S m₁) {o : Nat} {y : XReg} (ho : o + 4 ≤ 16960)
    (hw : ∀ i < 4, findWrite 0 (o + i) S.mem = some (.reg y, i)) :
    BytesAt m₁.dmem (r.off o) ((wordBytes (m.regs.getXReg y)).take 4) := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 4) (b := r.base) (sz := 16960) rfl ho hw
  rwa [bytes_low4] at this

/-- A literal's `n` bytes stored. -/
theorem bytesAt_lit (hm : Match (r.env m) S m₁) {o v n : Nat} (ho : o + n ≤ 16960)
    (hw : ∀ i < n, findWrite 0 (o + i) S.mem = some (.lit v, i)) {bs : List UInt8}
    (hb : (List.range n).map (byteOf (BitVec.ofNat 64 v)) = bs) : BytesAt m₁.dmem (r.off o) bs := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := n) (b := r.base) (sz := 16960) rfl ho hw
  rwa [show Sym.eval (r.env m) (.lit v) = BitVec.ofNat 64 v from rfl, hb] at this

end

/-- `PK.seed` in memory. -/
theorem bytesAt_seed {r : Run} {m : MachineData} (hI : r.Inputs m) :
    BytesAt m.dmem (r.off 72) r.seed := by
  have e : r.pkBytes = r.seed ++ r.pk.root := by
    simp [Run.seed, Run.pk, PublicKey.fromBytes]
  have h := hI.1
  rw [e] at h
  exact bytesAt_append_left h

variable [NativeRustcArm.Host]

/-- **The FORS key** (`b65` to `b70`). -/
theorem fors_key_spec : ForsKeySpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, hW, hR, h21, h22, h23⟩ := hA
  have hK : Keep r m := ⟨hF, hI, hW⟩
  have hRl := length_rootsBytes r
  have hAl := length_keyAdrs r
  have hSl := Run.length_seed r
  have hSd := bytesAt_seed hI
  have hR : BytesAt m.dmem (r.off 16056) (rootsBytes r) := hR
  -- b65: the copy of the roots
  refine Run.memcpyCall r hp hpre hc.1 Sphincs.SphincsVerify.b65_in_code rfl run_b65 rfl
    (a := 15256) (b := 16056) (n := 340) hK (knownOK_nil m) rfl rfl rfl
    ⟨by native_decide, by decide⟩ (by native_decide) (by native_decide) hRl fun m₁ hm₁ hK₁ hkb₁ ↦
      ⟨hkb₁ 16056 _ (by omega) (by rw [hRl]; rfl) hR, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_⟩
  have gR := hB₂
  have g21 := regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h21)
  have g22 := regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h22)
  have g23 : Run.RegIs m₂ .X23 (m.regs.getXReg .X23).toBitVec :=
    regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl rfl)
  have hT : wordBytes (m₂.regs.getXReg .X23) = be64 r.tree0 := by
    rw [UInt64.toBitVec_inj.mp g23]
    exact h23
  -- b66: the address, the memset of hasher A
  refine Run.memsetCall r hp hpre hc.1 Sphincs.SphincsVerify.b66_in_code rfl run_b66 rfl
    (a := 7512) (n := 344) hK₂ (knownOK_nil m₂) rfl rfl rfl
    ⟨by native_decide, by decide⟩ fun m₃ hm₃ hK₃ hkb₃ m₄ hK₄ hS₄ hkc₄ hB₄ ↦ ?_
  have gAd : BytesAt m₃.dmem (r.off 13656) (keyAdrs r) := by
    rw [keyAdrs_eq]
    refine bytesAt_cat (n := 1) rfl (bytesAt_lit hm₃ (o := 13656) (v := 0) (n := 1) (by native_decide)
      (by native_decide) (by native_decide)) (bytesAt_cat (n := 8) (by simp [be64]) ?_
      (bytesAt_cat (n := 1) rfl (bytesAt_lit hm₃ (o := 13656 + 1 + 8) (v := 4) (n := 1)
        (by native_decide) (by native_decide) (by native_decide)) (bytesAt_cat (n := 4) (by simp [be32]) ?_
        (bytesAt_lit hm₃ (o := 13656 + 1 + 8 + 1 + 4) (v := 0) (n := 8) (by native_decide) (by native_decide)
          (by native_decide)))))
    · rw [← hT]
      exact bytesAt_reg8 hm₃ (o := 13656 + 1) (by native_decide) (by native_decide)
    · have := bytesAt_reg4 hm₃ (o := 13656 + 1 + 8 + 1) (y := .X22) (by native_decide) (by native_decide)
      rwa [show m₂.regs.getXReg .X22 = r.leaf0 <<< 24 from UInt64.toBitVec_inj.mp g22,
        low4_leaf] at this
  have gR := hkc₄ 15256 _ (by omega) (by omega)
    (hkb₃ 15256 _ (by omega) (by rw [hRl]; rfl) gR)
  have gAd := hkc₄ 13656 _ (by omega) (by omega) gAd
  have g19 := regIs_of_saved hS₄ rfl (regIs_ptr hm₃ (y := .X19) (o := 7512) rfl)
  have g21 := regIs_of_saved hS₄ rfl (regIs_keep hm₃ rfl g21)
  have gH : HasherAt r m₄ 7512 [] := ⟨_, hB₄, Keccak.holds_new⟩
  -- b67: `PK.seed`
  refine Run.updateCall r hp hpre hc.1 Sphincs.SphincsVerify.b67_in_code rfl run_b67 rfl
    (a := 7512) (b := 72) (n := 20) hK₄ (knownOK_nil m₄) rfl rfl rfl ⟨by native_decide, by decide⟩
    (by native_decide) (by native_decide) hSl fun m₅ hm₅ hK₅ hkb₅ ↦
      ⟨hasherAt_keepB hkb₅ gH (by native_decide) rfl, bytesAt_seed hK₅.2.1, fun m₆ hK₆ hS₆ hkc₆ hH₆ ↦ ?_⟩
  have gR := hkc₆ 15256 _ (by omega) (by omega) (hkb₅ 15256 _ (by omega) (by rw [hRl]; rfl) gR)
  have gAd := hkc₆ 13656 _ (by omega) (by omega) (hkb₅ 13656 _ (by omega) (by rw [hAl]; rfl) gAd)
  have g19 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g19)
  have g21 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g21)
  -- b68: the address
  refine Run.updateCall r hp hpre hc.1 Sphincs.SphincsVerify.b68_in_code rfl run_b68 rfl
    (a := 7512) (b := 13656) (n := 22) hK₆ (knownOK_nil m₆) rfl rfl rfl ⟨by native_decide, by decide⟩
    (by native_decide) (by native_decide) hAl fun m₇ hm₇ hK₇ hkb₇ ↦
      ⟨hasherAt_keepB hkb₇ hH₆ (by native_decide) rfl, hkb₇ 13656 _ (by omega) (by rw [hAl]; rfl) gAd,
        fun m₈ hK₈ hS₈ hkc₈ hH₈ ↦ ?_⟩
  have gR := hkc₈ 15256 _ (by omega) (by omega) (hkb₇ 15256 _ (by omega) (by rw [hRl]; rfl) gR)
  have g19 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g19)
  have g21 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g21)
  -- b69: the roots
  refine Run.updateCall r hp hpre hc.1 Sphincs.SphincsVerify.b69_in_code rfl run_b69 rfl
    (a := 7512) (b := 15256) (n := 340) hK₈ (knownOK_nil m₈) rfl rfl rfl ⟨by native_decide, by decide⟩
    (by native_decide) (by native_decide) hRl fun m₉ hm₉ hK₉ hkb₉ ↦
      ⟨hasherAt_keepB hkb₉ hH₈ (by native_decide) rfl, hkb₉ 15256 _ (by omega) (by rw [hRl]; rfl) gR,
        fun m₁₀ hK₁₀ hS₁₀ hkc₁₀ hH₁₀ ↦ ?_⟩
  have g19 := regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g19)
  have g21 := regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g21)
  -- b70: the digest
  refine Run.finalizeCall r hp hpre hc.1 Sphincs.SphincsVerify.b70_in_code rfl run_b70 rfl
    (o := 16056) (a := 7512) hK₁₀ (knownOK_nil m₁₀) rfl rfl ⟨by native_decide, by decide⟩ (by native_decide)
    (by native_decide) fun m₁₁ hm₁₁ hK₁₁ hkb₁₁ ↦
      ⟨hasherAt_keepB hkb₁₁ hH₁₀ (by native_decide) rfl, fun m₁₂ hK₁₂ hS₁₂ hkc₁₂ hD ↦ .done _ ⟨rfl,
        hK₁₂.1, hK₁₂.2.1, hK₁₂.2.2, ?_, ?_, ?_⟩⟩
  · have e : r.forsPk ++ (Keccak.hashBytes (([] ++ r.seed ++ keyAdrs r) ++ rootsBytes r)).drop 20 =
        Keccak.hashBytes (([] ++ r.seed ++ keyAdrs r) ++ rootsBytes r) := by
      rw [forsPk_eq, List.nil_append, List.take_append_drop]
    rw [← e] at hD
    exact bytesAt_append_left hD
  · exact regIs_of_saved hS₁₂ rfl (regIs_keep hm₁₁ rfl g19)
  · exact regIs_of_saved hS₁₂ rfl (regIs_keep hm₁₁ rfl g21)

end

end NativeRustcArm.SphincsVerifyProof.ForsKey

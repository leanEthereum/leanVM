module

public import NativeRustcArm.SphincsVerify.ForsKey.Exec
public import NativeRustcArm.SphincsVerify.ForsKey.Idx
public import NativeRustcArm.SphincsVerify.Rev

/-!
# Region 3b, the FORS key: `ForsKeySpec`

From `b78` to `b83`: the address of type `4` (the tree's big-endian word, the key pair), a `memset`
of hasher A, `update` of `PK.seed`, of the 22 address bytes and of the 504 root bytes, `finalize`
into `signed` (`25640`): `th seed ADRS roots` is `r.forsPk`.
-/

namespace NativeRustcArm.SphincsVerifyProof.ForsKey

open NativeRustc NativeRustc.Sphincs NativeRustc.Keccak NativeRustcArm.Sym
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- The 28 roots' bytes. -/
def rootsBytes (r : Run) : List UInt8 := ((List.range 28).map r.forsRoot).flatten

/-- The FORS key's address: type `4` on the first layer's key. -/
def keyAdrs (r : Run) : List UInt8 := (r.key 0).adrs 4 0 0

end

public section

theorem length_th' (seed adrs m : List UInt8) : (th seed adrs m).length = 18 := by
  rw [th, List.length_take, length_hashBytes']
  rfl

theorem length_foldl18 {f : List UInt8 → Nat → List UInt8} (hf : ∀ c z, (f c z).length = 18) :
    ∀ (l : List Nat) (init : List UInt8), init.length = 18 → (l.foldl f init).length = 18
  | [], _, h => h
  | z :: l, _, _ => length_foldl18 hf l _ (hf _ z)

theorem length_forsRoot (r : Run) (c : Nat) : (r.forsRoot c).length = 18 := by
  unfold Run.forsRoot pathFold
  exact length_foldl18 (fun _ _ ↦ length_th' _ _ _) _ _ (length_th' _ _ _)

theorem length_rootsBytes (r : Run) : (rootsBytes r).length = 504 := by
  rw [rootsBytes, length_flatten_uniform' _ (by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    exact length_forsRoot r c), List.length_map, List.length_range]

theorem keyAdrs_eq (r : Run) : keyAdrs r = [0] ++ (be64 r.tree0 ++ ([4] ++
    (be32 r.leaf0.toUInt32 ++ (be32 0 ++ be32 0)))) := by
  rw [keyAdrs, OtsKey.adrs, adrs, Run.key0_tree, Run.key0_leaf]
  rfl

theorem length_keyAdrs (r : Run) : (keyAdrs r).length = 22 := by
  rw [keyAdrs_eq]
  simp [be32, be64]

theorem length_seed (r : Run) : r.seed.length = 18 := by
  simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]

theorem forsPk_eq (r : Run) :
    r.forsPk = (Keccak.hashBytes (r.seed ++ keyAdrs r ++ rootsBytes r)).take 18 := by
  rfl

/-- The 4 low bytes of a word. -/
theorem bytes_low4 (x : BitVec 64) :
    (List.range 4).map (byteOf x) = (wordBytes (UInt64.ofBitVec x)).take 4 := by
  rw [← bytes_word, ← List.map_take, List.take_range]
  rfl

/-- The leaf byte shifted by `24`: its low four bytes are the big-endian word. -/
theorem low4_leaf (r : Run) :
    (wordBytes (r.leaf0 <<< 24)).take 4 = be32 r.leaf0.toUInt32 := by
  unfold Run.leaf0
  generalize r.dg.getD 38 0 = d
  revert d
  decide

/-- Bytes of `xs` at `o`, of `ys` right after. -/
theorem bytesAt_cat {r : Run} {d : DataMem} {o k o' : Nat} {xs ys : List UInt8}
    (hx : BytesAt d (r.off o) xs) (hl : xs.length = k) (ho : o + k = o')
    (hy : BytesAt d (r.off o') ys) : BytesAt d (r.off o) (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by omega)
    rw [Run.off_add] at this
    rw [Run.off_add, show o + i = o' + (i - xs.length) by omega]
    simpa using this

theorem HasherAt.keepB {r : Run} {S : SState} {m m₁ : MachineData} (hk : KB r S m m₁) {a : Nat}
    {x : List UInt8} (h : HasherAt r m a x) (ha : a + 344 ≤ 25776)
    (hn : Run.noWriteIn S a 344 = true) : HasherAt r m₁ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by rw [hl]; exact hn) hb, hh⟩

theorem HasherAt.keepC {r : Run} {m₁ m₂ : MachineData} {a' n : Nat} (hk : KC r m₁ m₂ a' n)
    {a : Nat} {x : List UInt8} (h : HasherAt r m₁ a x) (ha : a + 344 ≤ 25776)
    (hd : a + 344 ≤ a' ∨ a' + n ≤ a) : HasherAt r m₂ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk a b (by omega) (by omega) hb, hh⟩

section
variable [Labels] {r : Run} {m m₁ : MachineData} {S : SState}

/-- A register's 8 bytes stored. -/
theorem bytesAt_reg8 (hm : Match (r.env m) S m₁) {o : Nat} {y : XReg} (ho : o + 8 ≤ 25776)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg y, i)) :
    BytesAt m₁.dmem (r.off o) (wordBytes (m.regs.getXReg y)) := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := r.base) (sz := 25776) rfl ho hw
  rwa [bytes_word] at this

/-- A register's 4 low bytes stored. -/
theorem bytesAt_reg4 (hm : Match (r.env m) S m₁) {o : Nat} {y : XReg} (ho : o + 4 ≤ 25776)
    (hw : ∀ i < 4, findWrite 0 (o + i) S.mem = some (.reg y, i)) :
    BytesAt m₁.dmem (r.off o) ((wordBytes (m.regs.getXReg y)).take 4) := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := 4) (b := r.base) (sz := 25776) rfl ho hw
  rwa [bytes_low4] at this

/-- A literal's `n` bytes stored. -/
theorem bytesAt_lit (hm : Match (r.env m) S m₁) {o v n : Nat} (ho : o + n ≤ 25776)
    (hw : ∀ i < n, findWrite 0 (o + i) S.mem = some (.lit v, i)) {bs : List UInt8}
    (hb : (List.range n).map (byteOf (BitVec.ofNat 64 v)) = bs) : BytesAt m₁.dmem (r.off o) bs := by
  have := hm.bytesAt_write (r := 0) (o := o) (n := n) (b := r.base) (sz := 25776) rfl ho hw
  rwa [show Sym.eval (r.env m) (.lit v) = BitVec.ofNat 64 v from rfl, hb] at this

end

/-- `PK.seed` in memory. -/
theorem bytesAt_seed {r : Run} {m : MachineData} (hI : r.Inputs m) :
    BytesAt m.dmem (r.off 56) r.seed := by
  have := bytesAt_append_left (xs := r.seed) (ys := r.pk.root) (by
    have e : r.pkBytes = r.seed ++ r.pk.root := by
      simp [Run.seed, Run.pk, PublicKey.fromBytes]
    have h := hI.1
    rwa [e] at h)
  exact this

variable [NativeRustcArm.Host]

/-- **The FORS key** (`b78` to `b82`). -/
theorem fors_key_spec : ForsKeySpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, hW, hR, h8, h21, h26, h22, h23⟩ := hA
  have hK : Keep r m := ⟨hF, hI, hW⟩
  have hRl := length_rootsBytes r
  have hAl := length_keyAdrs r
  have hSl := length_seed r
  have hSd := bytesAt_seed hI
  have hR : BytesAt m.dmem (r.off 25136) (rootsBytes r) := hR
  -- b78: the address, the memset of hasher A
  refine Run.memsetCall r hp hpre hc.1 Sphincs.SphincsVerify.b78_in_code rfl run_b78 rfl
    (a := 10520) (n := 344) hK (knownOK_ptr h21 (knownOK_nil m)) rfl rfl rfl
    ⟨by decide, by decide⟩ fun m₁ hm₁ hK₁ hkb₁ m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_
  have gAd : BytesAt m₁.dmem (r.off 22544) (keyAdrs r) := by
    rw [keyAdrs_eq]
    refine bytesAt_cat (bytesAt_lit hm₁ (o := 22544) (v := 0) (n := 1) (by decide) (by decide)
      (by decide)) rfl (rfl : 22544 + 1 = 22545) ?_
    refine bytesAt_cat (by rw [← h8]; exact bytesAt_reg8 hm₁ (o := 22545) (by decide) (by decide))
      (by simp [be64]) (rfl : 22545 + 8 = 22553) ?_
    refine bytesAt_cat (bytesAt_lit hm₁ (o := 22553) (v := 4) (n := 1) (by decide) (by decide)
      (by decide)) rfl (rfl : 22553 + 1 = 22554) ?_
    refine bytesAt_cat ?_ (by simp [be32]) (rfl : 22554 + 4 = 22558)
      (bytesAt_lit hm₁ (o := 22558) (v := 0) (n := 8) (by decide) (by decide) (by decide))
    have := bytesAt_reg4 hm₁ (o := 22554) (y := .X26) (by decide) (by decide)
    rwa [show m.regs.getXReg .X26 = r.leaf0 <<< 24 from UInt64.toBitVec_inj.mp h26, low4_leaf] at this
  have gR := hkc₂ 25136 _ (by omega) (by omega)
    (hkb₁ 25136 _ (by omega) (by rw [hRl]; rfl) hR)
  have gAd := hkc₂ 22544 _ (by omega) (by omega) gAd
  have g19 := regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .X19) (o := 10520) rfl)
  have g21 := regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .X21) (o := 22544) rfl)
  have g22 := regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h22)
  have g23 := regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h23)
  have gH : HasherAt r m₂ 10520 [] := ⟨_, hB₂, Keccak.holds_new⟩
  -- b79: `PK.seed`
  refine Run.updateCall r hp hpre hc.1 Sphincs.SphincsVerify.b79_in_code rfl run_b79 rfl
    (a := 10520) (b := 56) (n := 18) hK₂ (knownOK_nil m₂) rfl rfl rfl ⟨by decide, by decide⟩
    (by decide) (by decide) hSl fun m₃ hm₃ hK₃ hkb₃ ↦
      ⟨HasherAt.keepB hkb₃ gH (by decide) rfl, bytesAt_seed hK₃.2.1, fun m₄ hK₄ hS₄ hkc₄ hH₄ ↦ ?_⟩
  have gR := hkc₄ 25136 _ (by omega) (by omega) (hkb₃ 25136 _ (by omega) (by rw [hRl]; rfl) gR)
  have gAd := hkc₄ 22544 _ (by omega) (by omega) (hkb₃ 22544 _ (by omega) (by rw [hAl]; rfl) gAd)
  have g19 := regIs_of_saved hS₄ rfl (regIs_keep hm₃ rfl g19)
  have g21 := regIs_of_saved hS₄ rfl (regIs_keep hm₃ rfl g21)
  have g22 := regIs_of_saved hS₄ rfl (regIs_keep hm₃ rfl g22)
  have g23 := regIs_of_saved hS₄ rfl (regIs_keep hm₃ rfl g23)
  -- b80: the address
  refine Run.updateCall r hp hpre hc.1 Sphincs.SphincsVerify.b80_in_code rfl run_b80 rfl
    (a := 10520) (b := 22544) (n := 22) hK₄ (knownOK_nil m₄) rfl rfl rfl ⟨by decide, by decide⟩
    (by decide) (by decide) hAl fun m₅ hm₅ hK₅ hkb₅ ↦
      ⟨HasherAt.keepB hkb₅ hH₄ (by decide) rfl, hkb₅ 22544 _ (by omega) (by rw [hAl]; rfl) gAd,
        fun m₆ hK₆ hS₆ hkc₆ hH₆ ↦ ?_⟩
  have gR := hkc₆ 25136 _ (by omega) (by omega) (hkb₅ 25136 _ (by omega) (by rw [hRl]; rfl) gR)
  have g19 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g19)
  have g21 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g21)
  have g22 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g22)
  have g23 := regIs_of_saved hS₆ rfl (regIs_keep hm₅ rfl g23)
  -- b81: the roots
  refine Run.updateCall r hp hpre hc.1 Sphincs.SphincsVerify.b81_in_code rfl run_b81 rfl
    (a := 10520) (b := 25136) (n := 504) hK₆ (knownOK_nil m₆) rfl rfl rfl ⟨by decide, by decide⟩
    (by decide) (by decide) hRl fun m₇ hm₇ hK₇ hkb₇ ↦
      ⟨HasherAt.keepB hkb₇ hH₆ (by decide) rfl, hkb₇ 25136 _ (by omega) (by rw [hRl]; rfl) gR,
        fun m₈ hK₈ hS₈ hkc₈ hH₈ ↦ ?_⟩
  have g19 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g19)
  have g21 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g21)
  have g22 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g22)
  have g23 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ rfl g23)
  -- b82: the digest
  refine Run.finalizeCall r hp hpre hc.1 Sphincs.SphincsVerify.b82_in_code rfl run_b82 rfl
    (o := 25640) (a := 10520) hK₈ (knownOK_nil m₈) rfl rfl ⟨by decide, by decide⟩ (by decide)
    (by decide) fun m₉ hm₉ hK₉ hkb₉ ↦
      ⟨HasherAt.keepB hkb₉ hH₈ (by decide) rfl, fun m₁₀ hK₁₀ hS₁₀ hkc₁₀ hD ↦ .done _ ⟨rfl, hK₁₀.1,
        hK₁₀.2.1, hK₁₀.2.2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have e : r.forsPk ++ (Keccak.hashBytes (([] ++ r.seed ++ keyAdrs r) ++ rootsBytes r)).drop 18 =
        Keccak.hashBytes (([] ++ r.seed ++ keyAdrs r) ++ rootsBytes r) := by
      rw [forsPk_eq, List.nil_append, List.take_append_drop]
    rw [← e] at hD
    exact bytesAt_append_left hD
  · exact regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g19)
  · exact regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g22)
  · exact regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g21)
  · exact regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ rfl g23)

end

end NativeRustcArm.SphincsVerifyProof.ForsKey

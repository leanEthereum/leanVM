module

public import NativeRustcX64.XmssVerify.Digest.Call
public import NativeRustcX64.XmssVerify.Digest.Exec
public import NativeRustcX64.InlineTh.ByteNF

/-!
# Region 2, the digest: `DigestSpec` (x86-64)

From `AtDigest` at `b4` to `AtCodeword` at `b11`. `b4` writes the message's address (type 12,
`addr_bytes`) at `1336` and clears hasher A (`1776`, `Hasher::new`); `b5`, `b6` update it with
`P` (`96`) and the address; `b7` copies it to hasher B (`280`); `b8`, `b9` update that with the
message (its pointer at `8`) and the randomizer (`4348`); `b10` finalizes it to `1776`, whose
first 16 bytes are `message_digest`.
-/

namespace NativeRustcX64.XmssVerifyProof.Digest

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

public section

/-- **The message's address**: what `b4`'s three stores leave at `1336`, the leaf index's low
four bytes, `0x0C000000` and eight zero bytes. -/
theorem addr_bytes (e : UInt32) :
    (List.range 4).map (byteOf (BitVec.ofNat 64 e.toNat)) ++
        (List.range 4).map (byteOf (BitVec.ofNat 64 201326592)) ++
        (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = address (tweak 12 0 e) := by
  have h1 : (List.range 4).map (byteOf (BitVec.ofNat 64 e.toNat)) = u32Bytes e := by
    unfold u32Bytes leBytes
    refine List.map_congr_left fun t _ ↦ ?_
    have he : e.toNat < 2 ^ 64 := by have := e.toNat_lt; omega
    rw [byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.pow_mul]
  have h2 : (List.range 4).map (byteOf (BitVec.ofNat 64 201326592)) =
      (u32Bytes 0).take 3 ++ [(12 : UInt8) ||| (0 : UInt8) <<< 5] := by decide
  have h3 : (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 := by decide
  rw [h1, h2, h3, ← List.append_assoc]
  rfl

/-- `P` in the frame. -/
theorem Keep.pp {r : Run} {m : MachineData} (hK : Keep r m) : BytesAt m.dmem (r.off 96) r.pp := by
  have := BytesAt.slice hK.2.1 16 16
  rwa [Run.off_add, List.take_of_length_le (by rw [List.length_drop, r.hpk])] at this

/-- The randomizer in the frame. -/
theorem Keep.rand {r : Run} {m : MachineData} (hK : Keep r m) :
    BytesAt m.dmem (r.off 4348) r.sig.randomizer := by
  have := BytesAt.slice hK.2.2 1536 16
  have e : ((sigMem r.sig).drop 1536).take 16 = r.sig.randomizer :=
    SigMemBytes.sigMem_randomizer r.sigB r.hsig
  rwa [Run.off_add, e] at this

theorem length_pp (r : Run) : r.pp.length = 16 := by
  simp [Run.pp, Run.pk, PublicKey.fromBytes, r.hpk]

theorem length_address (tw : Tweak) : (address tw).length = 16 := by
  simp [address, length_u32Bytes]

/-- **Region 2, the digest** (x86-64). -/
theorem spec [Host] : DigestSpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, h13, hbp, hbx, h15, hmp⟩ := hA
  have hK : Keep r m := ⟨hF, hI⟩
  have hml : (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec r.msgPtr)).length = 8 :=
    NativeRustc.length_wordBytes _
  have hal := length_address (tweak 12 0 r.e)
  have hpl := length_pp r
  have hrl : r.sig.randomizer.length = 16 := SigMemBytes.length_randomizer r.sigB r.hsig
  -- b4: the address at `1336`, `memset` of hasher A
  refine Run.memsetCall r hp hpre hc b4_in_code rfl run_b4 rfl rfl (a := 1776) (n := 344) hK
    trivial rfl rfl rfl ⟨by decide, by decide⟩ fun m₁ hm₁ hkb₁ m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_
  have hA₁ : BytesAt m₁.dmem (r.off 1336) (address (tweak 12 0 r.e)) := by
    have w1 := frame_write_val hm₁ (o := 1336) (n := 4) (by decide)
      (v := .un .trunc .W32 (.reg .r13)) rfl
    have w2 := frame_write_val hm₁ (o := 1340) (n := 4) (by decide) (v := .lit 201326592) rfl
    have w3 := frame_write_val hm₁ (o := 1344) (n := 8) (by decide) (v := .lit 0) rfl
    have e1 : ∀ ret, (List.range 4).map (byteOf ((Sym.un .trunc .W32 (.reg .r13)).eval
        (r.env m (fun _ ↦ 0) ret))) = (List.range 4).map (byteOf r.eReg) := fun _ ↦
      List.map_congr_left fun t ht ↦ by
        have := List.mem_range.mp ht
        rw [← h13]
        exact InlineTh.byteOf_ext_low .W32 _ (by decide +revert)
    rw [e1] at w1
    rw [← addr_bytes]
    exact BytesAt.cat (BytesAt.cat w1 w2 (by simp)) w3 (by simp)
  have gA := hkc₂ 1336 _ (by rw [hal]; omega) (by rw [hal]; omega) hA₁
  have g14 := RegIs.of_saved hS₂ rfl (regIs_ptr hm₁ (y := .r14) (o := 1776) rfl)
  have gbp := RegIs.of_saved hS₂ rfl (regIs_reg hm₁ rfl hbp)
  have gbx := RegIs.of_saved hS₂ rfl (regIs_reg hm₁ rfl hbx)
  have g13 := RegIs.of_saved hS₂ rfl (regIs_reg hm₁ rfl h13)
  have g15 := RegIs.of_saved hS₂ rfl (regIs_reg hm₁ rfl h15)
  have gmp := hkc₂ 8 _ (by omega) (by omega) (hkb₁ 8 _ (by omega) (by rw [hml]; rfl) hmp)
  have gH : HasherAt r m₂ 1776 [] := ⟨_, hB₂, Keccak.holds_new⟩
  -- b5: `P`
  refine Run.updateCall r hp hpre hc b5_in_code rfl run_b5 rfl rfl (a := 1776) (b := 96) (n := 16)
    hK₂ (knownOK_ptr g14 (knownOK_ptr gbp trivial)) rfl rfl rfl ⟨by decide, by decide⟩
    (by decide) (by decide) hpl fun m₃ hm₃ hkb₃ ↦ ⟨gH.keepB hkb₃ (by decide) rfl,
      hkb₃ 96 _ (by rw [hpl]; omega) (by rw [hpl]; rfl) hK₂.pp, fun m₄ hK₄ hS₄ hkc₄ hH₄ ↦ ?_⟩
  have gA := hkc₄ 1336 _ (by rw [hal]; omega) (by rw [hal]; omega)
    (hkb₃ 1336 _ (by rw [hal]; omega) (by rw [hal]; rfl) gA)
  have g14 := RegIs.of_saved hS₄ rfl (regIs_ptr hm₃ (y := .r14) (o := 1776) rfl)
  have gbp := RegIs.of_saved hS₄ rfl (regIs_ptr hm₃ (y := .rbp) (o := 96) rfl)
  have gbx := RegIs.of_saved hS₄ rfl (regIs_reg hm₃ rfl gbx)
  have g13 := RegIs.of_saved hS₄ rfl (regIs_reg hm₃ rfl g13)
  have g15 := RegIs.of_saved hS₄ rfl (regIs_reg hm₃ rfl g15)
  have gmp := hkc₄ 8 _ (by omega) (by omega) (hkb₃ 8 _ (by omega) (by rw [hml]; rfl) gmp)
  -- b6: the address
  refine Run.updateCall r hp hpre hc b6_in_code rfl run_b6 rfl rfl (a := 1776) (b := 1336)
    (n := 16) hK₄ (knownOK_ptr g14 trivial) rfl rfl rfl ⟨by decide, by decide⟩ (by decide)
    (by decide) hal fun m₅ hm₅ hkb₅ ↦ ⟨hH₄.keepB hkb₅ (by decide) rfl,
      hkb₅ 1336 _ (by rw [hal]; omega) (by rw [hal]; rfl) gA, fun m₆ hK₆ hS₆ hkc₆ hH₆ ↦ ?_⟩
  have g14 := RegIs.of_saved hS₆ rfl (regIs_ptr hm₅ (y := .r14) (o := 1776) rfl)
  have gbp := RegIs.of_saved hS₆ rfl (regIs_reg hm₅ rfl gbp)
  have gbx := RegIs.of_saved hS₆ rfl (regIs_reg hm₅ rfl gbx)
  have g13 := RegIs.of_saved hS₆ rfl (regIs_reg hm₅ rfl g13)
  have g15 := RegIs.of_saved hS₆ rfl (regIs_reg hm₅ rfl g15)
  have gmp := hkc₆ 8 _ (by omega) (by omega) (hkb₅ 8 _ (by omega) (by rw [hml]; rfl) gmp)
  obtain ⟨hb, hbB, hbh⟩ := hH₆
  have hbl := Keccak.length_of_holds hbh
  -- b7: the copy to hasher B
  refine Run.memcpyCall r hp hpre hc b7_in_code rfl run_b7 rfl rfl (a := 280) (b := 1776)
    (n := 344) hK₆ (knownOK_ptr g14 ⟨g15, trivial⟩) rfl rfl rfl ⟨by decide, by decide⟩
    (by decide) (by decide) hbl fun m₇ hm₇ hkb₇ ↦
      ⟨hkb₇ 1776 hb (by omega) (by rw [hbl]; rfl) hbB, fun m₈ hK₈ hS₈ hkc₈ hB₈ ↦ ?_⟩
  have g12 := RegIs.of_saved hS₈ rfl (regIs_ptr hm₇ (y := .r12) (o := 280) rfl)
  have gbp := RegIs.of_saved hS₈ rfl (regIs_reg hm₇ rfl gbp)
  have gbx := RegIs.of_saved hS₈ rfl (regIs_reg hm₇ rfl gbx)
  have g13 := RegIs.of_saved hS₈ rfl (regIs_reg hm₇ rfl g13)
  have gmp := hkc₈ 8 _ (by omega) (by omega) (hkb₇ 8 _ (by omega) (by rw [hml]; rfl) gmp)
  have gH : HasherAt r m₈ 280 ([] ++ r.pp ++ address (tweak 12 0 r.e)) := ⟨hb, hB₈, hbh⟩
  -- b8: the message
  refine Run.updateCallMsg r hp hpre hc b8_in_code rfl run_b8 rfl rfl (a := 280) hK₈
    (knownOK_ptr g12 trivial) rfl rfl rfl ⟨by decide, by decide⟩ gmp fun m₉ hm₉ hkb₉ ↦
      ⟨gH.keepB hkb₉ (by decide) rfl, fun m₁₀ hK₁₀ hS₁₀ _ hH₁₀ ↦ ?_⟩
  have g12 := RegIs.of_saved hS₁₀ rfl (regIs_ptr hm₉ (y := .r12) (o := 280) rfl)
  have gbp := RegIs.of_saved hS₁₀ rfl (regIs_reg hm₉ rfl gbp)
  have gbx := RegIs.of_saved hS₁₀ rfl (regIs_reg hm₉ rfl gbx)
  have g13 := RegIs.of_saved hS₁₀ rfl (regIs_reg hm₉ rfl g13)
  -- b9: the randomizer
  refine Run.updateCall r hp hpre hc b9_in_code rfl run_b9 rfl rfl (a := 280) (b := 4348)
    (n := 16) hK₁₀ (knownOK_ptr g12 (knownOK_ptr gbx trivial)) rfl rfl rfl
    ⟨by decide, by decide⟩ (by decide) (by decide) hrl fun m₁₁ hm₁₁ hkb₁₁ ↦
      ⟨hH₁₀.keepB hkb₁₁ (by decide) rfl,
        hkb₁₁ 4348 _ (by rw [hrl]; omega) (by rw [hrl]; rfl) hK₁₀.rand, fun m₁₂ hK₁₂ hS₁₂ _ hH₁₂ ↦ ?_⟩
  have g12 := RegIs.of_saved hS₁₂ rfl (regIs_ptr hm₁₁ (y := .r12) (o := 280) rfl)
  have gbp := RegIs.of_saved hS₁₂ rfl (regIs_reg hm₁₁ rfl gbp)
  have g13 := RegIs.of_saved hS₁₂ rfl (regIs_reg hm₁₁ rfl g13)
  -- b10: the digest
  refine Run.finalizeCall r hp hpre hc b10_in_code rfl run_b10 rfl rfl (o := 1776) (a := 280)
    hK₁₂ (knownOK_ptr g12 trivial) rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide)
    fun m₁₃ hm₁₃ hkb₁₃ ↦ ⟨hH₁₂.keepB hkb₁₃ (by decide) rfl, fun m₁₄ hK₁₄ hS₁₄ _ hD₁₄ ↦
      .done _ ⟨rfl, hK₁₄.1, hK₁₄.2, ?_, RegIs.of_saved hS₁₄ rfl (regIs_reg hm₁₃ rfl g13),
        RegIs.of_saved hS₁₄ rfl (regIs_reg hm₁₃ rfl gbp)⟩⟩
  rw [List.nil_append] at hD₁₄
  exact take_of_bytesAt hD₁₄ 16

end

end NativeRustcX64.XmssVerifyProof.Digest

namespace NativeRustcX64.XmssVerifyProof

/-- **Region 2, the digest** (x86-64): from `b4` to `AtCodeword` at `b11`. -/
public theorem digest_spec [Host] : DigestSpec := Digest.spec

end NativeRustcX64.XmssVerifyProof

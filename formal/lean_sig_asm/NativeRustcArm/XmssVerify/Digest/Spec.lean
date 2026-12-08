module

public import NativeRustcArm.XmssVerify.Digest.Bytes

/-!
# Region 2, the message digest: `b4` to `b11`

`b4` stores the message address (type 12) at `3800` and clears hasher A at `2704` (`memset`);
`b5` and `b6` update it with `P` (at `32`) and the address; `b7` clones it to `1616` (`memcpy`);
`b8` and `b9` update the clone with the message (X19) and the randomizer (at `1596`); `b10`
finalizes the clone into hasher A's place: the digest's 16 bytes at `2704` (`digest_spec`).
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify Digest

public section

variable [NativeRustcArm.Host]

/-- **The message digest**: from `b4`, the machine reaches `b11` with the digest at `2704`. -/
theorem digest_spec : DigestSpec := by
  intro r hp hc hpre m hA
  obtain ⟨hF, hI, h19, h20, h21, h22, h25, h26⟩ := hA
  have hK : Keep r m := ⟨hF, hI⟩
  have hR : Regs r m := ⟨h19, h20, h21, h22, h25, h26⟩
  have hAl := length_address (tweak 12 0 r.e)
  -- b4: the address, hasher A cleared
  refine Run.memsetCall r hp hpre hc b4_in_code rfl run_b4 rfl (a := 2704) (n := 344) hK trivial rfl rfl rfl
    ⟨by decide, by decide⟩ fun m₁ hm₁ hK₁ _ m₂ hK₂ hS₂ hkc₂ hZ₂ ↦ ?_
  have hR := (hR.of_block hm₁ rfl (.inl rfl) rfl rfl rfl (.inl rfl)).of_saved hS₂
  have hAd : BytesAt m₁.dmem (r.off 3800) (address (tweak 12 0 r.e)) := by
    rw [msgAddress_eq]
    have w1 := frame_write_val hm₁ (o := 3800) (n := 4) (v := .reg .X21) (by decide) rfl
    have w2 := frame_write_lit hm₁ (o := 3804) (n := 4) (c := 201326592) (by decide) rfl
    have w3 := frame_write_lit hm₁ (o := 3808) (n := 8) (c := 0) (by decide) rfl
    rw [show (Sym.reg .X21).eval (r.env m) = r.e.toUInt64.toBitVec from h21] at w1
    exact BytesAt.cat w1 (BytesAt.cat w2 w3 (by simp)) (by simp)
  have hAd := hkc₂ 3800 _ (by rw [hAl]; omega) (by rw [hAl]; omega) hAd
  have hH : HasherAt r m₂ 2704 [] := ⟨_, hZ₂, Keccak.holds_new⟩
  -- b5: `P`
  refine Run.updateCall r hp hpre hc b5_in_code rfl run_b5 rfl (a := 2704) (b := 32) (n := 16) hK₂ ⟨known_ptr hR.2.2.2.2.2, trivial⟩
    rfl rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide) (length_pp r)
    fun m₃ hm₃ hK₃ hkb₃ ↦ ⟨hH.keepB hkb₃ (by decide) rfl, pp_at hK₃.2, fun m₄ hK₄ hS₄ hkc₄ hH ↦ ?_⟩
  have hR := (hR.of_block hm₃ rfl (.inl rfl) rfl rfl rfl (.inr rfl)).of_saved hS₄
  have hAd := hkc₄ 3800 _ (by rw [hAl]; omega) (by rw [hAl]; omega) (hkb₃ 3800 _ (by rw [hAl]; omega) (by rw [hAl]; rfl) hAd)
  -- b6: the address
  refine Run.updateCall r hp hpre hc b6_in_code rfl run_b6 rfl (a := 2704) (b := 3800) (n := 16) hK₄ trivial
    rfl rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide) hAl
    fun m₅ hm₅ hK₅ hkb₅ ↦ ⟨hH.keepB hkb₅ (by decide) rfl,
      hkb₅ 3800 _ (by rw [hAl]; omega) (by rw [hAl]; rfl) hAd, fun m₆ hK₆ hS₆ _ hH ↦ ?_⟩
  have hR := (hR.of_block hm₅ rfl (.inl rfl) rfl rfl rfl (.inl rfl)).of_saved hS₆
  obtain ⟨hb, hbB, hbh⟩ := hH
  have hbl := Keccak.length_of_holds hbh
  -- b7: the clone
  refine Run.memcpyCall r hp hpre hc b7_in_code rfl run_b7 rfl (a := 1616) (b := 2704) (n := 344)
    hK₆ trivial rfl rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide) hbl
    fun m₇ hm₇ hK₇ hkb₇ ↦ ⟨hkb₇ 2704 hb (by omega) (by rw [hbl]; rfl) hbB,
      fun m₈ hK₈ hS₈ _ hA₈ ↦ ?_⟩
  have hR := (hR.of_block hm₇ rfl (.inl rfl) rfl rfl rfl (.inl rfl)).of_saved hS₈
  have hH : HasherAt r m₈ 1616 _ := ⟨hb, hA₈, hbh⟩
  -- b8: the message
  refine Run.updateCallMsg r hp hpre hc b8_in_code rfl run_b8 rfl (a := 1616) hK₈ trivial rfl rfl hR.1 rfl
    ⟨by decide, by decide⟩ fun m₉ hm₉ hK₉ hkb₉ ↦
      ⟨hH.keepB hkb₉ (by decide) rfl, fun m₁₀ hK₁₀ hS₁₀ _ hH ↦ ?_⟩
  have hR := (hR.of_block hm₉ rfl (.inl rfl) rfl rfl rfl (.inl rfl)).of_saved hS₁₀
  -- b9: the randomizer
  refine Run.updateCall r hp hpre hc b9_in_code rfl run_b9 rfl (a := 1616) (b := 1596) (n := 16) hK₁₀ ⟨known_ptr hR.2.1, trivial⟩
    rfl rfl rfl ⟨by decide, by decide⟩ (by decide) (by decide) (length_rand r)
    fun m₁₁ hm₁₁ hK₁₁ hkb₁₁ ↦ ⟨hH.keepB hkb₁₁ (by decide) rfl, rand_at hK₁₁,
      fun m₁₂ hK₁₂ hS₁₂ _ hH ↦ ?_⟩
  have hR := (hR.of_block hm₁₁ rfl (.inr rfl) rfl rfl rfl (.inl rfl)).of_saved hS₁₂
  -- b10: the digest
  refine Run.finalizeCall r hp hpre hc b10_in_code rfl run_b10 rfl (o := 2704) (a := 1616) hK₁₂ trivial rfl rfl
    ⟨by decide, by decide⟩ (by decide) (by decide) fun m₁₃ hm₁₃ hK₁₃ hkb₁₃ ↦
      ⟨hH.keepB hkb₁₃ (by decide) rfl, fun m₁₄ hK₁₄ hS₁₄ _ hD ↦ .done _ ⟨rfl, ?_⟩⟩
  have hR := (hR.of_block hm₁₃ rfl (.inl rfl) rfl rfl rfl (.inl rfl)).of_saved hS₁₄
  refine ⟨hK₁₄.1, hK₁₄.2, ?_, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2⟩
  rw [← List.take_append_drop 16 (Keccak.hashBytes _)] at hD
  simpa only [Run.digest, messageDigest, List.nil_append] using BytesAt.left hD

end

end NativeRustcArm.XmssVerifyProof

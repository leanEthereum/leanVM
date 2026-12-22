module

public import NativeRustcArm.SphincsVerify.Digest.Idx

/-!
# The index words and the leaves' copy: `b31`, `b32`

`b31` reads the digest's bytes `22 .. 26`, stores the tree's low four bytes at `12` and the index at
`14456`, and copies the leaves' words from `7512` to `14464` (`memcpy`); `b32` stores the index's
words at `16` and `24`, the leaf's low four bytes at `36` and the leaves' address at `40`, and sets
the FORS loop's registers (`AtFors`), the tree's big-endian bytes among them.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

theorem Run.leaves_eq (r : Run) : leavesBytes r.dg 17 = wordsBytes (r.leaves.map Nat.toUInt64) := by
  unfold leavesBytes leafOf Run.leaves Run.digest messageDigest digestFields
  simp only [List.map_map]
  rfl

theorem wordBytes_eq_map (x : UInt64) : wordBytes x = (List.range 8).map (byteOf x.toBitVec) :=
  (bytes_word x.toBitVec).symm

/-- **Digest bytes loaded**: `n` bytes from byte `k` of the digest `H` at `15256`, in an environment
with the frame as region 0. -/
theorem load_digest {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env) {H : List UInt8}
    (h : BytesAt m.dmem (r.off 15256) H) (k n : Nat) (hk : k + n ≤ H.length) :
    env.load 0 (15256 + k) n = BitVec.ofInt 64 (Int.ofBytes ((H.drop k).take n)) := by
  rw [Env.load_of_bytesAt (bs := (H.drop k).take n) (by simp only [List.length_take, List.length_drop]; omega)]
  rw [hE.1, Env.base_eq hE.2]
  show BytesAt m.dmem (r.off (15256 + k)) _
  rw [← Run.off_add]
  exact bytesAt_slice h k n hk

/-- Digest byte `k` loaded. -/
theorem load_digest_one {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env) {H : List UInt8}
    (hH : H.length = 32) (h : BytesAt m.dmem (r.off 15256) H) (k : Nat) (hk : k < 32) :
    env.load 0 (15256 + k) 1 = BitVec.ofNat 64 (H.getD k 0).toNat := by
  rw [load_digest hE h k 1 (by omega),
    show (H.drop k).take 1 = [H.getD k 0] from (slice_digest H hH k 1 (by omega)).trans rfl]
  simp [Int.ofBytes]

/-- Digest bytes `22 .. 25` loaded together. -/
theorem load_digest_four {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env) {H : List UInt8}
    (hH : H.length = 32) (h : BytesAt m.dmem (r.off 15256) H) :
    env.load 0 15278 4 =
      BitVec.ofInt 64 (Int.ofBytes [H.getD 22 0, H.getD 23 0, H.getD 24 0, H.getD 25 0]) := by
  rw [show (15278 : Nat) = 15256 + 22 from rfl, load_digest hE h 22 4 (by omega),
    show (H.drop 22).take 4 = [H.getD 22 0, H.getD 23 0, H.getD 24 0, H.getD 25 0] from
      (slice_digest H hH 22 4 (by omega)).trans rfl]

theorem take4_word (x : UInt64) : (List.range 4).map (byteOf x.toBitVec) = (wordBytes x).take 4 := by
  rw [wordBytes_eq_map, ← List.map_take]
  rfl

variable [NativeRustcArm.Host]

/-- **`b31` and `b32`**: the index words, the tree's big-endian bytes, the leaves' copy and the
FORS loop's registers. -/
theorem words_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : AfterLoop r r.dg m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b33Offset ∧ r.AtFors st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b31Offset⟩ := by
  obtain ⟨hK, h48, hD, hL⟩ := hA
  have hlen := Run.length_dg r
  have hLl : (leavesBytes r.dg 17).length = 136 := by rw [length_leavesBytes]
  have hE := envF_ofMachine r m [] (fun _ ↦ 0)
  have h4 := load_digest_four hE hlen hD
  have he : (r.env m).load 0 15282 1 = BitVec.ofNat 64 (r.dg.getD 26 0).toNat :=
    load_digest_one hE hlen hD 26 (by omega)
  refine Run.memcpyCallX r hp hpre hc Sphincs.SphincsVerify.b31_in_code
    (j' := Sphincs.SphincsVerify.b32Offset) (by native_decide) run_b31 (by native_decide) hK
    (frame_matchD hpre hK (knownOK_nil m)) (r.frame_wf hpre hK.1 (fun _ ↦ 0)) hE
    (a := 14464) (b := 7512) (n := 136) rfl rfl rfl ⟨by native_decide, by decide⟩ (by native_decide)
    (by native_decide) (bs := leavesBytes r.dg 17) hLl fun m₁ hm₁ hK₁ hkb ↦
      ⟨hkb 7512 _ (by omega) (by rw [hLl]; native_decide) hL, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_⟩
  -- after `b31` and its `memcpy`
  have w12 : BytesAt m₁.dmem (r.off 12) ((wordBytes r.tree0).take 4) := by
    have := hm₁.bytesAt_write (r := 0) (o := 12) (n := 4) (b := r.base) (sz := 16960) rfl
      (by omega) (v := treeV) (by native_decide)
    rw [tree_eval _ _ _ _ _ h4, ← tree0_eq, take4_word] at this
    exact this
  have w14456 : r.WordAt m₁ 14456 r.idx := by
    have := hm₁.bytesAt_write (r := 0) (o := 14456) (n := 8) (b := r.base) (sz := 16960) rfl
      (by omega) (v := idxV) (by native_decide)
    rw [idx_eval _ _ _ _ _ _ h4 he, ← idx_eq_digest, bytes_word] at this
    exact this
  have x22 : (m₂.regs.getXReg .X22).toBitVec = r.idx.toBitVec := by
    rw [hS₂.1 .X22 rfl, hm₁.regs .X22 _ rfl]
    show idxV.eval _ = _
    rw [idx_eval _ _ _ _ _ _ h4 he, ← idx_eq_digest]
  have x23 : (m₂.regs.getXReg .X23).toBitVec = r.leaf0.toBitVec := by
    rw [hS₂.1 .X23 rfl, hm₁.regs .X23 _ rfl]
    show leafV.eval _ = _
    rw [leaf_eval _ _ he, ← leaf0_eq]
  have x20 := regIs_of_saved hS₂ rfl (regIs_ptrX hE hm₁ (y := .X20) (o := 7512) rfl)
  have x21 := regIs_of_saved hS₂ rfl (regIs_ptrX hE hm₁ (y := .X21) (o := 15256) rfl)
  have x25 := regIs_of_saved hS₂ rfl (regIs_ptrX hE hm₁ (y := .X25) (o := 14464) rfl)
  have x24 := regIs_of_saved hS₂ rfl (regIs_lit hm₁ (y := .X24) (c := 136) rfl)
  have k12 := hkc₂ 12 _ (by rw [List.length_take, NativeRustc.length_wordBytes]; native_decide)
    (by rw [List.length_take, NativeRustc.length_wordBytes]; native_decide) w12
  have k14456 := hkc₂ 14456 _ (by rw [NativeRustc.length_wordBytes]; native_decide)
    (by rw [NativeRustc.length_wordBytes]; native_decide) w14456
  have k48 := hkc₂ 48 _ (by rw [NativeRustc.length_wordBytes]; native_decide)
    (by rw [NativeRustc.length_wordBytes]; native_decide)
    (hkb 48 _ (by rw [NativeRustc.length_wordBytes]; native_decide)
      (by rw [NativeRustc.length_wordBytes]; native_decide) h48)
  -- `b32`
  refine Run.frameFallD r hp hpre Sphincs.SphincsVerify.b32_in_code
    (j' := Sphincs.SphincsVerify.b33Offset) (by native_decide) (by native_decide) run_b32 (by native_decide) hK₂
    (knownOK_nil m₂) fun m₃ hm₃ hK₃ hkb₃ ↦ ?_
  have ex22 : (r.env m₂).regs .X22 = r.idx.toBitVec := x22
  have ex23 : (r.env m₂).regs .X23 = (digestInt [r.dg.getD 26 0] 5).toBitVec := by
    rw [← leaf0_eq]; exact x23
  have w16 : r.WordAt m₃ 16 r.idx := by
    have := hm₃.bytesAt_write (r := 0) (o := 16) (n := 8) (b := r.base) (sz := 16960) rfl
      (by omega) (v := .reg .X22) (by native_decide)
    rw [show Sym.eval (r.env m₂) (.reg .X22) = r.idx.toBitVec from ex22, bytes_word] at this
    exact this
  have w24 : r.WordAt m₃ 24 r.tree0 := by
    have := hm₃.bytesAt_write (r := 0) (o := 24) (n := 8) (b := r.base) (sz := 16960) rfl
      (by omega) (v := .un (.ubfm 5 63) .W64 (.reg .X22)) (by native_decide)
    rw [tree_of_idx r _ ex22, bytes_word] at this
    exact this
  have w36 : BytesAt m₃.dmem (r.off 36) ((wordBytes r.leaf0).take 4) := by
    have := hm₃.bytesAt_write (r := 0) (o := 36) (n := 4) (b := r.base) (sz := 16960) rfl
      (by omega) (v := .reg .X23) (by native_decide)
    rw [show Sym.eval (r.env m₂) (.reg .X23) = r.leaf0.toBitVec from x23, take4_word] at this
    exact this
  have w40 : r.WordAt m₃ 40 (r.addr 14464) := by
    have := hm₃.bytesAt_write (r := 0) (o := 40) (n := 8) (b := r.base) (sz := 16960) rfl
      (by omega) (v := .reg .X25) (by native_decide)
    rw [show Sym.eval (r.env m₂) (.reg .X25) = r.off 14464 from x25, bytes_word] at this
    exact this
  have x23b : wordBytes (m₃.regs.getXReg .X23) = be64 r.tree0 := by
    have h := hm₃.regs .X23 _ rfl
    rw [wordBytes_eq_map, h]
    show (List.range 8).map (byteOf (Sym.eval (r.env m₂)
      (.un .rev .W64 (.un (.ubfm 5 63) .W64 (.reg .X22))))) = _
    rw [show Sym.eval (r.env m₂) (.un .rev .W64 (.un (.ubfm 5 63) .W64 (.reg .X22))) =
      UnOp.apply .rev .W64 r.tree0.toBitVec by rw [← tree_of_idx r _ ex22]; rfl, bytes_rev64]
  have x20' : Run.RegIs m₃ .X20 (r.off 7712) := by
    unfold Run.RegIs
    rw [hm₃.regs .X20 _ rfl]
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    rw [show (r.env m₂).regs .X20 = r.off 7512 from x20, show (200#64) = BitVec.ofNat 64 200 from rfl,
      Run.off_add]
  have x22' : Run.RegIs m₃ .X22 (r.leaf0 <<< 24).toBitVec := by
    have h := hm₃.regs .X22 _ rfl
    unfold Run.RegIs
    rw [h, leaf24_eval _ _ ex23, ← leaf0_eq]
  exact .done _ ⟨rfl, hK₃.1, hK₃.2, ⟨w16, w24, hkb₃ 12 _ (by rw [List.length_take, NativeRustc.length_wordBytes]; native_decide)
      (by rw [List.length_take, NativeRustc.length_wordBytes]; native_decide) k12, w36⟩,
    ⟨w40, hkb₃ 48 _ (by rw [NativeRustc.length_wordBytes]; native_decide)
      (by rw [NativeRustc.length_wordBytes]; native_decide) k48⟩,
    ⟨regIs_lit hm₃ (y := .X9) (c := 220) rfl, regIs_lit hm₃ (y := .X19) (c := 0) rfl, x20',
      regIs_keep hm₃ rfl x21, x22', x23b, regIs_keep hm₃ rfl x24, regIs_keep hm₃ rfl x25,
      regIs_lit hm₃ (y := .X26) (c := 3) rfl⟩,
    hkb₃ 14456 _ (by rw [NativeRustc.length_wordBytes]; native_decide)
      (by rw [NativeRustc.length_wordBytes]; native_decide) k14456,
    by rw [← Run.leaves_eq]; exact hkb₃ 14464 _ (by rw [hLl]; native_decide) (by rw [hLl]; native_decide) hB₂⟩

end

end NativeRustcArm.SphincsVerifyProof.Digest

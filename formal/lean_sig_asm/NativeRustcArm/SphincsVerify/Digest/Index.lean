module

public import NativeRustcArm.SphincsVerify.Digest.Idx

/-!
# The index words and the leaves' copy: `b31`

`b31` reads the digest's bytes `20 .. 23`, stores the index at `12224`, the leaves' words from `6464`
to `12232`, the index's words at `192`, `200`, `208`, the leaves' address at `216`, the leaf shifted
by 24 at `232` and the tree's big-endian bytes at `240`, and sets the FORS loop's registers
(`AtFors`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

public section

theorem Run.leaves_eq (r : Run) : leavesBytes r.dg 16 = wordsBytes (r.leaves.map Nat.toUInt64) := by
  unfold leavesBytes leafOf Run.leaves Run.digest messageDigest digestFields
  simp only [List.map_map]
  rfl

theorem wordBytes_eq_map (x : UInt64) : wordBytes x = (List.range 8).map (byteOf x.toBitVec) :=
  (bytes_word x.toBitVec).symm

/-- **Digest bytes loaded**: `n` bytes from byte `k` of the digest `H` at `12872`, in an environment
with the frame as region 0. -/
theorem load_digest {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env) {H : List UInt8}
    (h : BytesAt m.dmem (r.off 12872) H) (k n : Nat) (hk : k + n ≤ H.length) :
    env.load 0 (12872 + k) n = BitVec.ofInt 64 (Int.ofBytes ((H.drop k).take n)) := by
  rw [Env.load_of_bytesAt (bs := (H.drop k).take n) (by simp only [List.length_take, List.length_drop]; omega)]
  rw [hE.1, Env.base_eq hE.2]
  show BytesAt m.dmem (r.off (12872 + k)) _
  rw [← Run.off_add]
  exact bytesAt_slice h k n hk

/-- Digest byte `k` loaded. -/
theorem load_digest_one {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env) {H : List UInt8}
    (hH : H.length = 32) (h : BytesAt m.dmem (r.off 12872) H) (k : Nat) (hk : k < 32) :
    env.load 0 (12872 + k) 1 = BitVec.ofNat 64 (H.getD k 0).toNat := by
  rw [load_digest hE h k 1 (by omega),
    show (H.drop k).take 1 = [H.getD k 0] from (slice_digest H hH k 1 (by omega)).trans rfl]
  simp [Int.ofBytes]

/-- Digest bytes `20` and `21` loaded together. -/
theorem load_digest_two {r : Run} {m : MachineData} {env : Env} (hE : EnvF r m env) {H : List UInt8}
    (hH : H.length = 32) (h : BytesAt m.dmem (r.off 12872) H) :
    env.load 0 12892 2 = BitVec.ofNat 64 (H.getD 20 0).toNat |||
      BitVec.ofNat 64 (H.getD 21 0).toNat <<< 8 := by
  rw [show (12892 : Nat) = 12872 + 20 from rfl, load_digest hE h 20 2 (by omega),
    show (H.drop 20).take 2 = [H.getD 20 0, H.getD 21 0] from
      (slice_digest H hH 20 2 (by omega)).trans rfl]
  exact ofBytes_two _ _

variable [NativeRustcArm.Host]

/-- **`b31`**: the index words, the tree's big-endian bytes, the leaves' copy and the FORS loop's
registers. -/
theorem words_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hA : AfterLoop r r.dg m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b32Offset ∧ r.AtFors st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b31Offset⟩ := by
  obtain ⟨hK, h23, h25, hD, hL⟩ := hA
  have hlen := Run.length_dg r
  have hLl : (leavesBytes r.dg 16).length = 128 := by rw [length_leavesBytes]
  have hE := envF_ofMachine r m [] (fun _ ↦ 0)
  have h2 := load_digest_two hE hlen hD
  have hc : (r.env m).load 0 12894 1 = BitVec.ofNat 64 (r.dg.getD 22 0).toNat :=
    load_digest_one hE hlen hD 22 (by omega)
  have hd : (r.env m).load 0 12895 1 = BitVec.ofNat 64 (r.dg.getD 23 0).toNat :=
    load_digest_one hE hlen hD 23 (by omega)
  have hlt := leaf0_lt r
  rw [leaf0_eq] at hlt
  refine Run.frameFallD r hp hpre Sphincs.SphincsVerify.b31_in_code
    (j' := Sphincs.SphincsVerify.b32Offset) (by decide) (by decide) run_b31 (by decide) hK
    (knownOK_nil m) fun m₁ hm₁ hK₁ hkb ↦ ?_
  have w192 : r.WordAt m₁ 192 r.treeHi := by
    have := hm₁.bytesAt_write (r := 0) (o := 192) (n := 8) (b := r.base) (sz := 14592) rfl
      (by omega) (v := .un (.ubfm 59 58) .W64 (.un .rev .W64 treeT)) (by decide)
    rw [treeHi_eval _ _ _ _ h2 hc, bytes_word] at this
    show BytesAt m₁.dmem (r.off 192) (wordBytes (r.tree0 <<< 5))
    rw [tree0_eq]
    exact this
  have w200 : r.WordAt m₁ 200 r.leaf0 := by
    have := hm₁.bytesAt_write (r := 0) (o := 200) (n := 8) (b := r.base) (sz := 14592) rfl
      (by omega) (v := .bin .and .W64 (.load 0 12895 1) (.lit 31)) (by decide)
    rw [leaf_eval _ _ hd, bytes_word] at this
    rw [Run.WordAt, leaf0_eq]
    exact this
  have w208 : r.WordAt m₁ 208 r.tree0 := by
    have := hm₁.bytesAt_write (r := 0) (o := 208) (n := 8) (b := r.base) (sz := 14592) rfl
      (by omega) (v := .un .rev .W64 treeT) (by decide)
    rw [show Sym.eval _ (Sym.un .rev .W64 treeT) = _ from rev_tree_eval _ _ _ _ h2 hc,
      bytes_word] at this
    rw [Run.WordAt, tree0_eq]
    exact this
  have w216 : r.WordAt m₁ 216 (r.addr 12232) := by
    have := hm₁.bytesAt_write (r := 0) (o := 216) (n := 8) (b := r.base) (sz := 14592) rfl
      (by omega) (v := .ptr 0 12232) (by decide)
    have e : Sym.eval (r.env m) (.ptr 0 12232) = r.off 12232 := eval_ptr0X hE 12232
    rw [e, bytes_word] at this
    exact this
  have w232 : BytesAt m₁.dmem (r.off 232) (be32 r.leaf0.toUInt32) := by
    have := hm₁.bytesAt_write (r := 0) (o := 232) (n := 4) (b := r.base) (sz := 14592) rfl
      (by omega) (v := .un (.ubfm 8 7) .W32 (.bin .and .W64 (.load 0 12895 1) (.lit 31)))
      (by decide)
    rw [leaf24_eval _ _ hd, be32_leaf _ hlt] at this
    rw [leaf0_eq]
    exact this
  have w240 : BytesAt m₁.dmem (r.off 240) (be64 r.tree0) := by
    have := hm₁.bytesAt_write (r := 0) (o := 240) (n := 8) (b := r.base) (sz := 14592) rfl
      (by omega) (v := treeT) (by decide)
    rw [tree_eval _ _ _ _ h2 hc, bytes_rev64] at this
    rw [tree0_eq]
    exact this
  have w12224 : r.WordAt m₁ 12224 r.idx := by
    have := hm₁.bytesAt_write (r := 0) (o := 12224) (n := 8) (b := r.base) (sz := 14592) rfl
      (by omega) (v := .bin (.bfm 59 58) .W64 (.load 0 12895 1) (.un .rev .W64 treeT)) (by decide)
    rw [index_eval _ _ _ _ _ h2 hc hd, bytes_word] at this
    rw [Run.WordAt, idx_eq_digest]
    exact this
  have wl : BytesAt m₁.dmem (r.off 12232) (wordsBytes (r.leaves.map Nat.toUInt64)) := by
    rw [← Run.leaves_eq]
    exact copy hm₁ (r := 0) (o := 12232) (r' := 0) (o' := 6464) (n := 128) rfl (by omega)
      (by decide) hLl hL
  have x17 : wordBytes (m₁.regs.getXReg .X17) = be64 r.tree0 := by
    have h := hm₁.regs .X17 _ rfl
    rw [wordBytes_eq_map, h]
    show (List.range 8).map (byteOf (Sym.eval _ treeT)) = _
    rw [tree_eval _ _ _ _ h2 hc, bytes_rev64, tree0_eq]
  have x10 : Run.RegIs m₁ .X10 (r.leaf0 <<< 24).toBitVec := by
    have h := hm₁.regs .X10 _ rfl
    unfold Run.RegIs
    rw [h]
    show Sym.eval _ (Sym.un (.ubfm 8 7) .W32 (.bin .and .W64 (.load 0 12895 1) (.lit 31))) = _
    rw [leaf24_eval _ _ hd, leaf0_eq]
  exact .done _ ⟨rfl, hK₁.1, hK₁.2, ⟨w192, w200, w208⟩, ⟨w216, w232, w240⟩,
    ⟨regIs_lit hm₁ (y := .X8) (c := 198) rfl, regIs_lit hm₁ (y := .X9) (c := 3) rfl, x10,
      regIs_ptrX hE hm₁ (y := .X11) (o := 288) rfl, regIs_ptrX hE hm₁ (y := .X13) (o := 12232) rfl,
      x17, regIs_ptrX hE hm₁ (y := .X19) (o := 6664) rfl,
      regIs_lit hm₁ (y := .X20) (c := 0) rfl, regIs_keep hm₁ rfl h23, regIs_keep hm₁ rfl h25,
      regIs_lit hm₁ (y := .X28) (c := 136) rfl⟩, w12224, wl⟩

end

end NativeRustcArm.SphincsVerifyProof.Digest

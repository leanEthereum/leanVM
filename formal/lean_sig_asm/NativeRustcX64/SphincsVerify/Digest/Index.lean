module

public import NativeRustcX64.SphincsVerify.Digest.Fields
public import NativeRustcX64.SphincsVerify.Digest.Copy
public import NativeRustcX64.SphincsVerify.Digest.Exec
public import NativeRustcX64.SphincsVerify.Spec
import Mathlib.Tactic.IntervalCases

/-!
# `digest_fields`' index and the copy of the leaves (x86-64)

`b31` stores the index's words (`808`, `792`, `800`, `816`, `780`, `8048`), copies the 16 leaves
from `2000` to `8056` (`rep movsq`) and sets the FORS loop's registers: `AtFors` at `b32`
(`copy_step`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

public section

theorem ofBytes_two (a b : UInt8) : BitVec.ofInt 64 (Int.ofBytes [a, b]) =
    BitVec.setWidth 64 a.toBitVec ||| BitVec.setWidth 64 b.toBitVec <<< 8 := by
  have h : Int.ofBytes [a, b] = ((b.toNat * 256 + a.toNat : Nat) : Int) := by
    simp [Int.ofBytes]
  rw [h, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    UInt8.toNat_toBitVec, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat * 256 + a.toNat < 2 ^ 64), Nat.or_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha]
  simp [Nat.shiftLeft_eq]

section
variable [Labels] {r : Run} {m : MachineData} {ret : BitVec 64} {H : List UInt8}

/-- A byte of the digest at `1352`, loaded. -/
theorem digest_load_byte (h : BytesAt m.dmem (r.off 1352) H) {k o' : Nat} (hk : k < H.length)
    (ho : 1352 + k = o') :
    (r.env m (fun _ ↦ 0) ret).load 0 o' 1 = BitVec.setWidth 64 (H.getD k 0).toBitVec := by
  subst ho
  rw [Env.load_of_bytesAt (n := 1) (bs := [H.getD k 0]) rfl ?_]
  · apply BitVec.eq_of_toNat_eq
    simp [Int.ofBytes]
  · intro i hi
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
    subst hi
    have := h k hk
    rw [Run.off_add] at this
    simpa [Run.off, List.getD_eq_getElem?_getD, hk] using this

/-- Two bytes of the digest at `1372`, loaded. -/
theorem digest_load_two (h : BytesAt m.dmem (r.off 1352) H) (hk : 22 ≤ H.length) :
    (r.env m (fun _ ↦ 0) ret).load 0 1372 2 =
      BitVec.setWidth 64 (H.getD 20 0).toBitVec ||| BitVec.setWidth 64 (H.getD 21 0).toBitVec <<< 8 := by
  rw [Env.load_of_bytesAt (n := 2) (bs := [H.getD 20 0, H.getD 21 0]) rfl ?_, ofBytes_two]
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · have h20 := h 20 (by omega)
    have e : r.base + 1372#64 + 0#64 = r.off 1352 + BitVec.ofNat 64 20 := by
      simp only [Run.off]
      bv_omega
    show m.dmem.get? (r.base + 1372#64 + 0#64) = some (H.getD 20 0)
    rw [e, h20]
    simp [List.getD_eq_getElem?_getD, show 20 < H.length by omega]
  · have h21 := h 21 (by omega)
    have e : r.base + 1372#64 + 1#64 = r.off 1352 + BitVec.ofNat 64 21 := by
      simp only [Run.off]
      bv_omega
    show m.dmem.get? (r.base + 1372#64 + 1#64) = some (H.getD 21 0)
    rw [e, h21]
    simp [List.getD_eq_getElem?_getD, show 21 < H.length by omega]

/-- **`AtFors`** from the state after `b31`: the registers, the index's words and the copy of the
leaves, all read off the literal state (`run_b31Post`). -/
theorem atFors_of_match (r : Run) (hpre : r.Pre) {m m3 : MachineData} (hK : Keep r m)
    (hD : BytesAt m.dmem (r.off 1352) (hdigest r))
    (hLv : BytesAt m.dmem (r.off 2000) (leavesBytes (hdigest r) 16))
    (hwf : (r.env m (fun _ ↦ 0) 0).WF) {S3 : SState}
    (hS : exec (b31.drop 20) s31m = some (S3, .fall))
    (hm3 : Match (r.env m (fun _ ↦ 0) 0) S3 m3) : r.AtFors m3 := by
  obtain rfl := (Prod.mk.inj (Option.some.inj (run_b31Post.symm.trans hS))).1
  have hl := length_hdigest r
  have lA := digest_load_two (r := r) (m := m) (ret := 0) hD (by omega)
  have lC := digest_load_byte (r := r) (m := m) (ret := 0) hD (k := 22) (o' := 1374) (by omega) rfl
  have lD := digest_load_byte (r := r) (m := m) (ret := 0) hD (k := 23) (o' := 1375) (by omega) rfl
  have ht := tree_eval _ _ _ _ lA lC
  have hl5 := leaf31_eval _ _ lD
  have hidx := idx_eval _ _ _ _ _ lA lC lD
  have hI := idx_eq r
  have hshr := idx_shr ((hdigest r).getD 20 0) ((hdigest r).getD 21 0) ((hdigest r).getD 22 0)
    ((hdigest r).getD 23 0)
  have hand := idx_and ((hdigest r).getD 20 0) ((hdigest r).getD 21 0) ((hdigest r).getD 22 0)
    ((hdigest r).getD 23 0)
  rw [← hI] at hshr hand
  have hts : treeSym.eval (r.env m (fun _ ↦ 0) 0) = UnOp.apply .bswap .W64
      (digestInt [(hdigest r).getD 20 0, (hdigest r).getD 21 0, (hdigest r).getD 22 0] 23).toBitVec := by
    rw [← ht, bswap_bswap]
  have hy : (digestInt [(hdigest r).getD 23 0] 5).toBitVec.toNat < 256 := by
    have := digestInt_leaf_lt ((hdigest r).getD 23 0)
    simp only [UInt64.toNat_toBitVec]
    omega
  have hv : ((r.key 0).leaf).toNat = (digestInt [(hdigest r).getD 23 0] 5).toBitVec.toNat := by
    rw [Run.key, key0_leaf, hand, UInt64.toNat_toUInt32]
    have := digestInt_leaf_lt ((hdigest r).getD 23 0)
    simp only [UInt64.toNat_toBitVec]
    omega
  have htree : (r.key 0).tree = r.idx >>> (5 : UInt64) := by rw [Run.key, key0_tree]
  have w816 : BytesAt m3.dmem (r.off 816) (be64 (r.key 0).tree) := by
    have := hm3.bytesAt_write (r := 0) (o := 816) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := treeSym) (by decide)
    rw [hts, bytes_bswap64, UInt64.ofBitVec_toBitVec, ← hshr, ← htree] at this
    exact this
  have w780 : BytesAt m3.dmem (r.off 780) (be32 (r.key 0).leaf) := by
    have := hm3.bytesAt_write (r := 0) (o := 780) (n := 4) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .bin .shl .W32 leafSym31 (.lit 24)) (by decide)
    simp only [Sym.eval] at this
    rw [hl5, bytes_leafWord4 _ _ hy hv] at this
    exact this
  have w8048 : r.WordAt m3 8048 r.idx := by
    have := hm3.bytesAt_write (r := 0) (o := 8048) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := idxSym) (by decide)
    rw [hidx, bytes_word, UInt64.ofBitVec_toBitVec, ← hI] at this
    exact this
  have w808 : r.WordAt m3 808 (r.idx >>> (5 : UInt64)) := by
    have := hm3.bytesAt_write (r := 0) (o := 808) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .un .bswap .W64 treeSym) (by decide)
    simp only [Sym.eval] at this
    rw [ht, bytes_word, UInt64.ofBitVec_toBitVec, ← hshr] at this
    exact this
  have w800 : r.WordAt m3 800 (r.idx &&& (31 : UInt64)) := by
    have := hm3.bytesAt_write (r := 0) (o := 800) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := leafSym31) (by decide)
    rw [hl5, bytes_word, UInt64.ofBitVec_toBitVec, ← hand] at this
    exact this
  have w792 : r.WordAt m3 792 ((r.idx >>> (5 : UInt64)) <<< (5 : UInt64)) := by
    have := hm3.bytesAt_write (r := 0) (o := 792) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .bin .shl .W32 (.un .bswap .W64 treeSym) (.lit 5)) (by decide)
    simp only [Sym.eval] at this
    rw [ht, shl5_eval, bytes_word, UInt64.ofBitVec_toBitVec, ← hshr] at this
    exact this
  have wl : BytesAt m3.dmem (r.off 8056) (leavesBytes (hdigest r) 16) := by
    have hlen : (leavesBytes (hdigest r) 16).length = 128 := length_leavesBytes _ _
    exact copy hm3 (r := 0) (o := 8056) (r' := 0) (o' := 2000) (n := 128) (B := r.base)
      (sz := frameRegion) rfl (by decide) (by decide) hlen hLv
  refine ⟨Run.Frame.of_match r hpre hK.1 hm3 hwf rfl (by decide),
    inputs_of_block hpre hm3 hwf (by decide) hK.2, regIs_lit hm3 (y := .rdi) (c := 0) rfl,
    regIs_ptr hm3 (y := .r13) (o := 2000) rfl, regIs_ptr hm3 (y := .r15) (o := 2200) rfl,
    hm3.regs .r14 _ rfl, hm3.regs .r12 _ rfl, ?_, ?_, w816, w780, w8048, ?_, w808, w800, w792⟩
  · have h : reg m3 .rbx = treeSym.eval (r.env m (fun _ ↦ 0) 0) := hm3.regs .rbx treeSym rfl
    show wordBytes (UInt64.ofBitVec (reg m3 .rbx)) = _
    rw [h, hts, ← bytes_word, bytes_bswap64, UInt64.ofBitVec_toBitVec, ← hshr, ← htree]
  · have h := hm3.regs .rbp (.bin .shl .W32 leafSym31 (.lit 24)) rfl
    simp only [Sym.eval] at h
    change reg m3 .rbp = _ at h
    show wordBytes (UInt64.ofBitVec (reg m3 .rbp)) = _
    rw [h, hl5, bytes_leafWord _ _ hy hv]
  · rw [leaves_bytes]
    exact wl

end

theorem b31_lengths :
    (b31.take 19).length = 19 ∧ (b31.drop 20).length = 9 ∧ b31.length = 29 := by decide +kernel

/-- `b31`'s directives before the `rep movsq`, the `rep movsq`, and the rest, in the code. -/
theorem b31_parts : (b31.take 19).IsInfixAt Sphincs.SphincsVerify.code b31Offset ∧
    [repMovsq].IsInfixAt Sphincs.SphincsVerify.code (b31Offset + 19) ∧
    (b31.drop 20).IsInfixAt Sphincs.SphincsVerify.code (b31Offset + 20) := by
  have h := b31_in_code
  rw [b31_split] at h
  obtain ⟨hA, hB⟩ := List.IsInfixAt.append h
  rw [b31_lengths.1] at hB
  obtain ⟨hB, hC⟩ := List.IsInfixAt.append (a := [repMovsq]) hB
  exact ⟨hA, hB, hC⟩

/-- **The `rep movsq` of `b31`'s state** is `s31m`. -/
theorem s31m_eq {S1 : SState} {x : Exit} (h : exec (b31.take 19) (Run.frameState []) = some (S1, x)) :
    S1.repMovsq = some s31m := by
  have hsome : S1.repMovsq.isSome = true := by
    rw [run_b31Pre] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    decide +kernel
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hsome
  rw [hX]
  unfold s31m
  rw [h]
  simp [hX]

variable [Host]

/-- **`b31`**: the index's words, the leaves copied, the FORS loop's registers. -/
theorem copy_step (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hdfk : DfKept) {m : MachineData} (hL : AfterLoop r (hdigest r) m) (hdf : m.df = false) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b32Offset ∧ r.AtFors st.data)
      ⟨m, r.pc b31Offset⟩ := by
  obtain ⟨hK, hD, hLv⟩ := hL
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) 0
  have hm0 := Run.frame_match r hpre hK.1 (knownOK_nil m 0)
  obtain ⟨hA, hM, hP⟩ := b31_parts
  have hA' := hA.trans hp.1 (by decide)
  have hM' := hM.trans hp.1 (by decide)
  have hP' := hP.trans hp.1 (by decide)
  have h1 := Eventually.dfKept hdfk
    (exec_sound hA' run_b31Pre hwf (fun _ h ↦ nomatch h) hm0)
  refine eventually_trans _ _ _ _ h1 fun st1 ⟨⟨hm1, hpc1⟩, hdf1⟩ ↦ ?_
  obtain ⟨m1, pc1⟩ := st1
  simp only [PcOk, b31_lengths.1] at hpc1
  simp only at hdf1
  subst hpc1
  rw [hdf] at hdf1
  refine eventually_trans _ _ _ _ (step1_rep_movsq hM' (S' := s31m) (s31m_eq run_b31Pre) hwf.toWFRo hm1 hdf1)
    fun st2 ⟨hm2, hpc2, _⟩ ↦ ?_
  obtain ⟨m2, pc2⟩ := st2
  simp only at hpc2
  rw [show r.k + b31Offset + 19 + 1 = r.k + (b31Offset + 20) by omega] at hpc2
  subst hpc2
  refine exec_then hP' run_b31Post hwf (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨m3, pc3⟩ := st3
  simp only [PcOk, b31_lengths.2.1] at hpc3
  refine .done _ ⟨?_, atFors_of_match r hpre hK hD hLv hwf run_b31Post hm3⟩
  rw [hpc3, Run.pc, show r.k + (b31Offset + 20) + 9 = r.k + b32Offset by
    have := b31_next
    have := b31_lengths.2.2
    omega]

end

end NativeRustcX64.SphincsVerifyProof.Digest

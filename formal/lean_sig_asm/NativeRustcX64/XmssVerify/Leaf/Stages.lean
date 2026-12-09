module

public import NativeRustcX64.XmssVerify.Leaf.Keep

/-!
# The leaf's stages (x86-64)

One theorem per block `b46` to `b51`, each with its call: the ends copied to `352` (`stage46`),
the leaf's address at `1648` and the leaf's hasher at `1952` zeroed (`stage47`), updated with `P`,
the address and the ends (`stage_update`, for `b48`, `b49`, `b50`), finalized to `120`
(`stage51`). `Mid ends m`: the frame, the inputs, the carried bytes, R14 and the ends at `352`.
`Hashing ends x m`: also RBX and the address at `1648`, and the hasher at `1952` has absorbed `x`.
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcX64.Sym
  NativeRustcX64.Xmss.XmssVerify

public section

/-- Between the leaf's calls: the frame, the inputs, the carried bytes, R14 the ends' copy at
`352`. -/
@[expose] def Mid (r : Run) (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1296 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧
    Run.RegIs m .r14 (r.off 352) ∧ BytesAt m.dmem (r.off 352) ends.flatten

/-- While hashing: also RBX the hasher's address, the leaf's address at `1648`, the hasher at
`1952` having absorbed `x`. -/
@[expose] def Hashing (r : Run) (ends : List (List UInt8)) (x : List UInt8) (m : MachineData) :
    Prop :=
  Mid r ends m ∧ Run.RegIs m .rbx (r.off 1952) ∧ BytesAt m.dmem (r.off 1648) (adrs 1 r.e 0 0) ∧
    HasherAt r m 1952 x

variable [Labels] in
/-- The bytes of a literal a block writes. -/
theorem bytes_lit (env : Env) (n c : Nat) :
    (List.range n).map (byteOf ((Sym.lit c).eval env)) =
      (List.range n).map (byteOf (BitVec.ofNat 64 c)) := rfl

theorem length_be32 (x : UInt32) : (be32 x).length = 4 := by
  simp [be32, length_u32Bytes]

variable [Host] {r : Run}

/-- **`b46`**: `memcpy(352, 1952, 1296)`, the ends' copy. -/
theorem stage46 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b47Offset ∧ Mid r ends st.data ∧
      BytesAt st.data.dmem (r.off 92) (be32 r.e)) ⟨m, r.pc b46Offset⟩ := by
  obtain ⟨hEl, hF, hI, hC, hB, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b46Offset + b46.length)).toBitVec
  refine blk r hp b46_in_code (List.cons_ne_nil _ _) run_b46 hwf (fun _ _ ↦ rfl)
    (match_S0 hpre hF hC _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 352) := regIs_ptr (o := 352) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1952) := regIs_ptr (o := 1952) hm rfl
  have h2 : (reg st.data .rdx).toNat = 1296 := toNat_of_lit hm rfl (by decide)
  have h14 : Run.RegIs st.data .r14 (r.off 352) := regIs_ptr (o := 352) hm rfl
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hB' := r.bytesAt_kept hpre hm hwf (by rw [length_be32]; decide) hB
    (by rw [length_be32]; decide)
  refine call_then hpc hc.memcpy (r.memcpy_pre hpre hc' h0 h1 h2 (by decide) (by decide) (by decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by decide) (by decide)
    (by decide) hout
  have he := bytesOf_of_bytesAt hE'
  rw [hEl] at he
  rw [he] at hcp
  exact .done _ ⟨hpc'.trans (by rw [b46_next]),
    ⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl h14, hcp⟩,
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout (by rw [length_be32]; decide)
      (by rw [length_be32]; decide) hB'⟩

/-- **`b47`**: the leaf's address `adrs(1, e, 0, 0)` at `1648`, `memset(1952, 0, 344)`, the
leaf's hasher. -/
theorem stage47 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hB : BytesAt m.dmem (r.off 92) (be32 r.e)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b48Offset ∧ Hashing r ends [] st.data)
      ⟨m, r.pc b47Offset⟩ := by
  obtain ⟨hEl, hF, hI, hC, h14, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b47Offset + b47.length)).toBitVec
  refine blk r hp b47_in_code (List.cons_ne_nil _ _) run_b47 hwf (fun _ _ ↦ rfl)
    (match_S1 hpre hF hC h14 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 1952) := regIs_ptr (o := 1952) hm rfl
  have hbx : Run.RegIs st.data .rbx (r.off 1952) := regIs_ptr (o := 1952) hm rfl
  have h14' : Run.RegIs st.data .r14 (r.off 352) := regIs_ptr (o := 352) hm rfl
  have h1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have h2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hA : BytesAt st.data.dmem (r.off 1648) (adrs 1 r.e 0 0) := by
    have e1 := frame_write_val hm (o := 1648) (n := 1) (v := .lit 0) (by decide) (by decide)
    have e2 := frame_write_val hm (o := 1649) (n := 8) (v := .lit 0) (by decide) (by decide)
    have e3 := frame_write_val hm (o := 1657) (n := 1) (v := .lit 1) (by decide) (by decide)
    have e4 := frame_write_load hm (o := 1658) (o' := 92) (n := 4) (by decide) (by decide)
      (length_be32 r.e) (by decide) hB
    have e5 := frame_write_val hm (o := 1662) (n := 8) (v := .lit 0) (by decide) (by decide)
    rw [bytes_lit, show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] by decide] at e1
    rw [bytes_lit, show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 by
      decide] at e2 e5
    rw [bytes_lit, show (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] by decide] at e3
    rw [adrs_leaf]
    exact BytesAt.cat e1 (BytesAt.cat e2 (BytesAt.cat e3 (BytesAt.cat e4 e5
      (by rw [length_be32])) rfl) rfl) rfl
  refine call_then hpc hc.memset (r.memset_pre hpre hc' h0 h2 (by decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by decide) (by decide)
    (by decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5192)
    (hd : o + bs.length ≤ 1952 ∨ 1952 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout ho hd hb
  rw [h1] at hz
  exact .done _ ⟨hpc'.trans (by rw [b47_next]),
    ⟨⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl h14', k (by omega) (by omega) hE'⟩,
      RegIs.of_saved hS rfl hbx,
      k (by rw [length_adrs]; decide) (by rw [length_adrs]; decide) hA, ⟨_, hz, holds_new⟩⟩⟩

/-- **`b48` to `b50`**: `update(1952, o, n)`, the hasher absorbs the `n` bytes `y` at `o`. -/
theorem stage_update (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt code j) {S : SState}
    (hx : exec ds leafS = some (S, .call NativeRustcX64.Common.Update.entryLabel))
    {ends : List (List UInt8)} {x : List UInt8} {m : MachineData} (h : Hashing r ends x m)
    {o n : Nat} {y : List UInt8} (hy : BytesAt m.dmem (r.off o) y) (hyl : y.length = n)
    (ho : o + n ≤ 1952) (hw : Run.frameWrites S = true)
    (hk : (Run.noWriteIn S 56 36 && Run.noWriteIn S 3248 1894 && Run.noWriteIn S 160 4 &&
      Run.noWriteIn S 336 8) = true)
    (hk' : (Run.noWriteIn S 352 1296 && Run.noWriteIn S 1648 22 && Run.noWriteIn S 1952 344 &&
      Run.noWriteIn S o n) = true)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (h0 : S.reg .rdi = some (.ptr 0 ((1952 : Nat) : Int)))
    (h1 : S.reg .rsi = some (.ptr 0 (o : Int))) (h2 : S.reg .rdx = some (.lit n))
    (hbx : S.reg .rbx = some (.ptr 0 ((1952 : Nat) : Int)))
    (h14 : S.reg .r14 = some (.ptr 0 ((352 : Nat) : Int)))
    (hbp : S.reg .rbp = some (.ptr 0 ((74 : Nat) : Int))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc (j + ds.length) ∧
      Hashing r ends (x ++ y) st.data) ⟨m, r.pc j⟩ := by
  obtain ⟨⟨hEl, hF, hI, hC, h140, hE⟩, hbx0, hA, hH⟩ := h
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk'
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec
  refine blk r hp hb (fun h ↦ by simp [h, exec] at hx) hx hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hC h140 hbx0 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf hsp hw hk hbp
  have h0' : Run.RegIs st.data .rdi (r.off 1952) := regIs_ptr hm h0
  have h1' : Run.RegIs st.data .rsi (r.off o) := regIs_ptr hm h1
  have h2' : (reg st.data .rdx).toNat = n := toNat_of_lit hm h2 (by omega)
  have kb := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5192)
    (hb : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn S o bs.length = true) ↦
    r.bytesAt_kept hpre hm hwf ho hb hn
  have hE' := kb (by omega) hE (by rw [hEl]; exact k1)
  have hA' := kb (by rw [length_adrs]; decide) hA (by rw [length_adrs]; exact k2)
  have hH' := hH.keep fun bs hl hb ↦ kb (by rw [hl]; decide) hb (by rw [hl]; exact k3)
  have hy' : bytesOf st.data.dmem (r.off o) n = y := by
    rw [← hyl]
    exact bytesOf_of_bytesAt (kb (by omega) hy (by rw [hyl]; exact k4))
  refine call_then hpc hc.update (r.update_pre hpre hc' h0' h1' h2' (by decide) (by omega)
    (by omega) hH'.holds_some) fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp' (by decide) (by decide)
    (by decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5192)
    (hd : o + bs.length ≤ 1952 ∨ 1952 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout ho hd hb
  have hP := hh x hH'.holds
  rw [hy'] at hP
  exact .done _ ⟨hpc',
    ⟨⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl (regIs_ptr hm h14), k (by omega) (by omega) hE'⟩,
      RegIs.of_saved hS rfl (regIs_ptr hm hbx),
      k (by rw [length_adrs]; decide) (by rw [length_adrs]; decide) hA',
      ⟨_, Hasher.bytesAt_bytesOf (r.frame_mapped hpre hF2.2.2.2 (a := 1952) (n := 344)
        (by decide)).1, hP⟩⟩⟩

/-- **`b51`**: `finalize(120, 1952)`, the leaf's 32 bytes, its first 18 the leaf. -/
theorem stage51 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Hashing r ends (r.pp ++ adrs 1 r.e 0 0 ++ ends.flatten) m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b52Offset ∧
      r.AtFold (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b51Offset⟩ := by
  obtain ⟨⟨hEl, hF, hI, hC, h14, hE⟩, hbx, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b51Offset + b51.length)).toBitVec
  refine blk r hp b51_in_code (List.cons_ne_nil _ _) run_b51 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hC h14 hbx _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 120) := regIs_ptr (o := 120) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1952) := regIs_ptr (o := 1952) hm rfl
  have hH' := hH.keep fun bs hl hb ↦
    r.bytesAt_kept hpre hm hwf (by rw [hl]; decide) hb (by rw [hl]; decide)
  refine call_then hpc hc.finalize (r.finalize_pre hpre hc' h0 h1 (by decide) (by decide)
    (by decide) hH'.holds_some) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0 h1 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by decide) (by decide)
    (by decide) hout
  rw [finalize_eq hH'.holds] at hf
  have hleaf : wotsLeafHash r.pp r.e ends = (hashBytes (r.pp ++ adrs 1 r.e 0 0 ++
      ends.flatten)).take 18 := rfl
  exact .done _ ⟨hpc'.trans (by rw [b51_next]),
    by rw [hleaf, List.length_take, length_hashBytes]; rfl, hF2, hI2, hC2,
    by rw [hleaf]; exact take_of_bytesAt hf 18⟩

end

end NativeRustcX64.XmssVerifyProof.Leaf

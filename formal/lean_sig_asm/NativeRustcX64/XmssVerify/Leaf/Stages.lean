module

public import NativeRustcX64.XmssVerify.Leaf.Keep

/-!
# The leaf's stages (x86-64)

One theorem per block `b48` to `b53`, each with its call: the ends copied to `704` (`stage48`),
the leaf's address at `2104` and the leaf's hasher at `5296` zeroed (`stage49`), updated with `P`,
the address and the ends (`stage_update`, for `b50`, `b51`, `b52`), finalized to `136`
(`stage53`). `Mid ends m`: the frame, the inputs, the carried bytes, RBX and the ends at `704`.
`Hashing ends x m`: also R14 and the address at `2104`, and the hasher at `5296` has absorbed `x`.
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcX64.Sym
  NativeRustcX64.Xmss.XmssVerify

public section

/-- Between the leaf's calls: the frame, the inputs, the carried bytes, RBX the ends' copy at
`704`. -/
@[expose] def Mid (r : Run) (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1296 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧
    Run.RegIs m .rbx (r.off 704) ∧ BytesAt m.dmem (r.off 704) ends.flatten

/-- While hashing: also R14 the hasher's address, the leaf's address at `2104`, the hasher at
`5296` having absorbed `x`. -/
@[expose] def Hashing (r : Run) (ends : List (List UInt8)) (x : List UInt8) (m : MachineData) :
    Prop :=
  Mid r ends m ∧ Run.RegIs m .r14 (r.off 5296) ∧ BytesAt m.dmem (r.off 2104) (adrs 1 r.e 0 0) ∧
    HasherAt r m 5296 x

variable [Labels] in
/-- The bytes of a literal a block writes. -/
theorem bytes_lit (env : Env) (n c : Nat) :
    (List.range n).map (byteOf ((Sym.lit c).eval env)) =
      (List.range n).map (byteOf (BitVec.ofNat 64 c)) := rfl

theorem length_be32 (x : UInt32) : (be32 x).length = 4 := by
  simp [be32, length_u32Bytes]

variable [Host] {r : Run}

/-- **`b48`**: `memcpy(704, 2104, 1296)`, the ends' copy. -/
theorem stage48 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b49Offset ∧ Mid r ends st.data ∧
      BytesAt st.data.dmem (r.off 68) (be32 r.e)) ⟨m, r.pc b48Offset⟩ := by
  obtain ⟨hEl, hF, hI, hC, hB, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b48Offset + b48.length)).toBitVec
  refine blk r hp b48_in_code (List.cons_ne_nil _ _) run_b48 hwf (fun _ _ ↦ rfl)
    (match_S0 hpre hF hC _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 704) := regIs_ptr (o := 704) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 2104) := regIs_ptr (o := 2104) hm rfl
  have h2 : (reg st.data .rdx).toNat = 1296 := toNat_of_lit hm rfl (by decide)
  have hbx : Run.RegIs st.data .rbx (r.off 704) := regIs_ptr (o := 704) hm rfl
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hB' := r.bytesAt_kept hpre hm hwf (by rw [length_be32]; decide) hB
    (by rw [length_be32]; decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hc' h0 h1 h2 (by decide) (by decide) (by decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by decide) (by decide)
    (by decide) hout
  have he := bytesOf_of_bytesAt hE'
  rw [hEl] at he
  rw [he] at hcp
  exact .done _ ⟨hpc'.trans (by rw [b48_next]),
    ⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl hbx, hcp⟩,
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout (by rw [length_be32]; decide)
      (by rw [length_be32]; decide) hB'⟩

/-- **`b49`**: the leaf's address `adrs(1, e, 0, 0)` at `2104`, `memset(5296, 0, 344)`, the
leaf's hasher. -/
theorem stage49 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hB : BytesAt m.dmem (r.off 68) (be32 r.e)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b50Offset ∧ Hashing r ends [] st.data)
      ⟨m, r.pc b49Offset⟩ := by
  obtain ⟨hEl, hF, hI, hC, hbx, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b49Offset + b49.length)).toBitVec
  refine blk r hp b49_in_code (List.cons_ne_nil _ _) run_b49 hwf (fun _ _ ↦ rfl)
    (match_S1 hpre hF hC hbx _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 5296) := regIs_ptr (o := 5296) hm rfl
  have h14 : Run.RegIs st.data .r14 (r.off 5296) := regIs_ptr (o := 5296) hm rfl
  have hbx' : Run.RegIs st.data .rbx (r.off 704) := regIs_ptr (o := 704) hm rfl
  have h1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have h2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; decide)
  have hA : BytesAt st.data.dmem (r.off 2104) (adrs 1 r.e 0 0) := by
    have e1 := frame_write_val hm (o := 2104) (n := 1) (v := .lit 0) (by decide) (by decide)
    have e2 := frame_write_val hm (o := 2105) (n := 8) (v := .lit 0) (by decide) (by decide)
    have e3 := frame_write_val hm (o := 2113) (n := 1) (v := .lit 1) (by decide) (by decide)
    have e4 := frame_write_load hm (o := 2114) (o' := 68) (n := 4) (by decide) (by decide)
      (length_be32 r.e) (by decide) hB
    have e5 := frame_write_val hm (o := 2118) (n := 8) (v := .lit 0) (by decide) (by decide)
    rw [bytes_lit, show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] by decide] at e1
    rw [bytes_lit, show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 by
      decide] at e2 e5
    rw [bytes_lit, show (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] by decide] at e3
    rw [adrs_leaf]
    exact BytesAt.cat e1 (BytesAt.cat e2 (BytesAt.cat e3 (BytesAt.cat e4 e5
      (by rw [length_be32])) rfl) rfl) rfl
  refine call_then hpc hc.2.1 (r.memset_pre hpre hc' h0 h2 (by decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by decide) (by decide)
    (by decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
    (hd : o + bs.length ≤ 5296 ∨ 5296 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout ho hd hb
  rw [h1] at hz
  exact .done _ ⟨hpc'.trans (by rw [b49_next]),
    ⟨⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl hbx', k (by omega) (by omega) hE'⟩,
      RegIs.of_saved hS rfl h14,
      k (by rw [length_adrs]; decide) (by rw [length_adrs]; decide) hA, ⟨_, hz, holds_new⟩⟩⟩

/-- **`b50` to `b52`**: `update(5296, o, n)`, the hasher absorbs the `n` bytes `y` at `o`. -/
theorem stage_update (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt code j) {S : SState}
    (hx : exec ds leafS = some (S, .call NativeRustcX64.Common.Update.entryLabel))
    {ends : List (List UInt8)} {x : List UInt8} {m : MachineData} (h : Hashing r ends x m)
    {o n : Nat} {y : List UInt8} (hy : BytesAt m.dmem (r.off o) y) (hyl : y.length = n)
    (ho : o + n ≤ 5296) (hw : Run.frameWrites S = true)
    (hk : (Run.noWriteIn S 72 36 && Run.noWriteIn S 3400 1894 && Run.noWriteIn S 168 4 &&
      Run.noWriteIn S 208 8) = true)
    (hk' : (Run.noWriteIn S 704 1296 && Run.noWriteIn S 2104 22 && Run.noWriteIn S 5296 344 &&
      Run.noWriteIn S o n) = true)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (h0 : S.reg .rdi = some (.ptr 0 ((5296 : Nat) : Int)))
    (h1 : S.reg .rsi = some (.ptr 0 (o : Int))) (h2 : S.reg .rdx = some (.lit n))
    (hbx : S.reg .rbx = some (.ptr 0 ((704 : Nat) : Int)))
    (h14 : S.reg .r14 = some (.ptr 0 ((5296 : Nat) : Int)))
    (h15 : S.reg .r15 = some (.ptr 0 ((90 : Nat) : Int))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc (j + ds.length) ∧
      Hashing r ends (x ++ y) st.data) ⟨m, r.pc j⟩ := by
  obtain ⟨⟨hEl, hF, hI, hC, hbx0, hE⟩, h140, hA, hH⟩ := h
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk'
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec
  refine blk r hp hb (fun h ↦ by simp [h, exec] at hx) hx hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hC hbx0 h140 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf hsp hw hk h15
  have h0' : Run.RegIs st.data .rdi (r.off 5296) := regIs_ptr hm h0
  have h1' : Run.RegIs st.data .rsi (r.off o) := regIs_ptr hm h1
  have h2' : (reg st.data .rdx).toNat = n := toNat_of_lit hm h2 (by omega)
  have kb := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
    (hb : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn S o bs.length = true) ↦
    r.bytesAt_kept hpre hm hwf ho hb hn
  have hE' := kb (by omega) hE (by rw [hEl]; exact k1)
  have hA' := kb (by rw [length_adrs]; decide) hA (by rw [length_adrs]; exact k2)
  have hH' := hH.keep fun bs hl hb ↦ kb (by rw [hl]; decide) hb (by rw [hl]; exact k3)
  have hy' : bytesOf st.data.dmem (r.off o) n = y := by
    rw [← hyl]
    exact bytesOf_of_bytesAt (kb (by omega) hy (by rw [hyl]; exact k4))
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hc' h0' h1' h2' (by decide) (by omega)
    (by omega) hH'.holds_some) fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp' (by decide) (by decide)
    (by decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
    (hd : o + bs.length ≤ 5296 ∨ 5296 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by decide) (by decide) hout ho hd hb
  have hP := hh x hH'.holds
  rw [hy'] at hP
  exact .done _ ⟨hpc',
    ⟨⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl (regIs_ptr hm hbx), k (by omega) (by omega) hE'⟩,
      RegIs.of_saved hS rfl (regIs_ptr hm h14),
      k (by rw [length_adrs]; decide) (by rw [length_adrs]; decide) hA',
      ⟨_, Hasher.bytesAt_bytesOf (r.frame_mapped hpre hF2.2.2.2 (a := 5296) (n := 344)
        (by decide)).1, hP⟩⟩⟩

/-- **`b53`**: `finalize(136, 5296)`, the leaf's 32 bytes, its first 18 the leaf. -/
theorem stage53 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Hashing r ends (r.pp ++ adrs 1 r.e 0 0 ++ ends.flatten) m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b54Offset ∧
      r.AtFold (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b53Offset⟩ := by
  obtain ⟨⟨hEl, hF, hI, hC, hbx, hE⟩, h14, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b53Offset + b53.length)).toBitVec
  refine blk r hp b53_in_code (List.cons_ne_nil _ _) run_b53 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hC hbx h14 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by decide) (by decide)
  have h0 : Run.RegIs st.data .rdi (r.off 136) := regIs_ptr (o := 136) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 5296) := regIs_ptr (o := 5296) hm rfl
  have hH' := hH.keep fun bs hl hb ↦
    r.bytesAt_kept hpre hm hwf (by rw [hl]; decide) hb (by rw [hl]; decide)
  refine call_then hpc hc.2.2.2.1 (r.finalize_pre hpre hc' h0 h1 (by decide) (by decide)
    (by decide) hH'.holds_some) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0 h1 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by decide) (by decide)
    (by decide) hout
  rw [finalize_eq hH'.holds] at hf
  have hleaf : wotsLeafHash r.pp r.e ends = (hashBytes (r.pp ++ adrs 1 r.e 0 0 ++
      ends.flatten)).take 18 := rfl
  exact .done _ ⟨hpc'.trans (by rw [b53_next]),
    by rw [hleaf, List.length_take, length_hashBytes]; rfl, hF2, hI2, hC2,
    by rw [hleaf]; exact take_of_bytesAt hf 18⟩

end

end NativeRustcX64.XmssVerifyProof.Leaf

module

public import NativeRustcX64.XmssVerify.Leaf.Keep

/-!
# The leaf's stages (x86-64)

One theorem per block `b45` to `b50`, each with its call: the ends copied to `1136` (`stage46`),
the leaf's address at `440` and the leaf's hasher at `2736` zeroed (`stage47`), updated with `P`,
the address and the ends (`stage_update`, for `b47`, `b48`, `b49`), finalized to `200`
(`stage51`). `Mid ends m`: the frame, the inputs, the carried bytes, R15 and RBX and the ends at
`1136`. `Hashing ends x m`: also R14 and the address at `440`, and the hasher at `2736` has
absorbed `x`.
-/

namespace NativeRustcX64.XmssVerifyProof.Leaf

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss NativeRustcX64.Sym
  NativeRustcX64.Xmss.XmssVerify

public section

/-- Between the leaf's calls: the frame, the inputs, the carried bytes, R15 `P`'s address, RBX the
ends' copy at `1136`. -/
@[expose] def Mid (r : Run) (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1600 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧
    Run.RegIs m .r15 (r.off 180) ∧ Run.RegIs m .rbx (r.off 1136) ∧
      BytesAt m.dmem (r.off 1136) ends.flatten

/-- While hashing: also R14 the hasher's address, the leaf's address at `440`, the hasher at
`2736` having absorbed `x`. -/
@[expose] def Hashing (r : Run) (ends : List (List UInt8)) (x : List UInt8) (m : MachineData) :
    Prop :=
  Mid r ends m ∧ Run.RegIs m .r14 (r.off 2736) ∧ BytesAt m.dmem (r.off 440) (adrs 1 r.e 0 0) ∧
    HasherAt r m 2736 x

variable [Labels] in
/-- The bytes of a literal a block writes. -/
theorem bytes_lit (env : Env) (n c : Nat) :
    (List.range n).map (byteOf ((Sym.lit c).eval env)) =
      (List.range n).map (byteOf (BitVec.ofNat 64 c)) := rfl

theorem length_be32 (x : UInt32) : (be32 x).length = 4 := by
  simp [be32, length_u32Bytes]

variable [Host] {r : Run}

/-- **`b45`**: `memcpy(1136, 2736, 1600)`, the ends' copy. -/
theorem stage46 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : r.AtLeaf ends m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b46Offset ∧ Mid r ends st.data ∧
      BytesAt st.data.dmem (r.off 12) (be32 r.e)) ⟨m, r.pc b45Offset⟩ := by
  obtain ⟨hEl, hF, hI, hC, hB, h15, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b45Offset + b45.length)).toBitVec
  refine blk r hp b45_in_code (List.cons_ne_nil _ _) run_b45 hwf (fun _ _ ↦ rfl)
    (match_S0 hpre hF h15 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by native_decide) (by native_decide)
  have h0 : Run.RegIs st.data .rdi (r.off 1136) := regIs_ptr (o := 1136) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 2736) := regIs_ptr (o := 2736) hm rfl
  have h2 : (reg st.data .rdx).toNat = 1600 := toNat_of_lit hm rfl (by native_decide)
  have hbx : Run.RegIs st.data .rbx (r.off 1136) := regIs_ptr (o := 1136) hm rfl
  have h15' : Run.RegIs st.data .r15 (r.off 180) := regIs_ptr (o := 180) hm rfl
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; native_decide)
  have hB' := r.bytesAt_kept hpre hm hwf (by rw [length_be32]; native_decide) hB
    (by rw [length_be32]; native_decide)
  refine call_then hpc hc.memcpy (r.memcpy_pre hpre hc' h0 h1 h2 (by native_decide) (by native_decide) (by native_decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by native_decide) (by native_decide)
    (by native_decide) hout
  have he := bytesOf_of_bytesAt hE'
  rw [hEl] at he
  rw [he] at hcp
  exact .done _ ⟨hpc'.trans (by rw [b45_next]),
    ⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl h15', RegIs.of_saved hS rfl hbx, hcp⟩,
    r.bytesAt_of_call hpre hc' (by native_decide) (by native_decide) hout (by rw [length_be32]; native_decide)
      (by rw [length_be32]; native_decide) hB'⟩

/-- **`b46`**: the leaf's address `adrs(1, e, 0, 0)` at `440`, `memset(2736, 0, 344)`, the
leaf's hasher. -/
theorem stage47 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Mid r ends m) (hB : BytesAt m.dmem (r.off 12) (be32 r.e)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b47Offset ∧ Hashing r ends [] st.data)
      ⟨m, r.pc b46Offset⟩ := by
  obtain ⟨hEl, hF, hI, hC, h15, hbx, hE⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b46Offset + b46.length)).toBitVec
  refine blk r hp b46_in_code (List.cons_ne_nil _ _) run_b46 hwf (fun _ _ ↦ rfl)
    (match_S1 hpre hF hbx h15 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by native_decide) (by native_decide)
  have h0 : Run.RegIs st.data .rdi (r.off 2736) := regIs_ptr (o := 2736) hm rfl
  have h14 : Run.RegIs st.data .r14 (r.off 2736) := regIs_ptr (o := 2736) hm rfl
  have hbx' : Run.RegIs st.data .rbx (r.off 1136) := regIs_ptr (o := 1136) hm rfl
  have h15' : Run.RegIs st.data .r15 (r.off 180) := regIs_ptr (o := 180) hm rfl
  have h1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have h2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by native_decide)
  have hE' := r.bytesAt_kept hpre hm hwf (by omega) hE (by rw [hEl]; native_decide)
  have hA : BytesAt st.data.dmem (r.off 440) (adrs 1 r.e 0 0) := by
    have e1 := frame_write_val hm (o := 440) (n := 1) (v := .lit 0) (by native_decide) (by native_decide)
    have e2 := frame_write_val hm (o := 441) (n := 8) (v := .lit 0) (by native_decide) (by native_decide)
    have e3 := frame_write_val hm (o := 449) (n := 1) (v := .lit 1) (by native_decide) (by native_decide)
    have e4 := frame_write_load hm (o := 450) (o' := 12) (n := 4) (by native_decide) (by native_decide)
      (length_be32 r.e) (by native_decide) hB
    have e5 := frame_write_val hm (o := 454) (n := 8) (v := .lit 0) (by native_decide) (by native_decide)
    rw [bytes_lit, show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] by native_decide] at e1
    rw [bytes_lit, show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 by
      native_decide] at e2 e5
    rw [bytes_lit, show (List.range 1).map (byteOf (BitVec.ofNat 64 1)) = [1] by native_decide] at e3
    rw [adrs_leaf]
    exact BytesAt.cat e1 (BytesAt.cat e2 (BytesAt.cat e3 (BytesAt.cat e4 e5
      (by rw [length_be32])) rfl) rfl) rfl
  refine call_then hpc hc.memset (r.memset_pre hpre hc' h0 h2 (by native_decide))
    fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by native_decide) (by native_decide)
    (by native_decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
    (hd : o + bs.length ≤ 2736 ∨ 2736 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by native_decide) (by native_decide) hout ho hd hb
  rw [h1] at hz
  exact .done _ ⟨hpc'.trans (by rw [b46_next]),
    ⟨⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl h15', RegIs.of_saved hS rfl hbx',
      k (by omega) (by omega) hE'⟩,
      RegIs.of_saved hS rfl h14,
      k (by rw [length_adrs]; native_decide) (by rw [length_adrs]; native_decide) hA, ⟨_, hz, holds_new⟩⟩⟩

/-- **`b47` to `b49`**: `update(2736, o, n)`, the hasher absorbs the `n` bytes `y` at `o`. -/
theorem stage_update (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt code j) {S : SState}
    (hx : exec ds leafS = some (S, .call NativeRustcX64.Common.Update.entryLabel))
    {ends : List (List UInt8)} {x : List UInt8} {m : MachineData} (h : Hashing r ends x m)
    {o n : Nat} {y : List UInt8} (hy : BytesAt m.dmem (r.off o) y) (hyl : y.length = n)
    (ho : o + n ≤ 2736) (hw : Run.frameWrites S = true)
    (hk : (Run.noWriteIn S 160 40 && Run.noWriteIn S 4336 2264 && Run.noWriteIn S 640 8 &&
      Run.noWriteIn S 276 4) = true)
    (hk' : (Run.noWriteIn S 1136 1600 && Run.noWriteIn S 440 22 && Run.noWriteIn S 2736 344 &&
      Run.noWriteIn S o n) = true)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (h0 : S.reg .rdi = some (.ptr 0 ((2736 : Nat) : Int)))
    (h1 : S.reg .rsi = some (.ptr 0 (o : Int))) (h2 : S.reg .rdx = some (.lit n))
    (h14 : S.reg .r14 = some (.ptr 0 ((2736 : Nat) : Int)))
    (hbx : S.reg .rbx = some (.ptr 0 ((1136 : Nat) : Int)))
    (h15 : S.reg .r15 = some (.ptr 0 ((180 : Nat) : Int))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc (j + ds.length) ∧
      Hashing r ends (x ++ y) st.data) ⟨m, r.pc j⟩ := by
  obtain ⟨⟨hEl, hF, hI, hC, h150, hbx0, hE⟩, h140, hA, hH⟩ := h
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk'
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec
  refine blk r hp hb (fun h ↦ by simp [h, exec] at hx) hx hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hbx0 h140 h150 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf hsp hw hk
  have h0' : Run.RegIs st.data .rdi (r.off 2736) := regIs_ptr hm h0
  have h1' : Run.RegIs st.data .rsi (r.off o) := regIs_ptr hm h1
  have h2' : (reg st.data .rdx).toNat = n := toNat_of_lit hm h2 (by omega)
  have kb := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
    (hb : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn S o bs.length = true) ↦
    r.bytesAt_kept hpre hm hwf ho hb hn
  have hE' := kb (by omega) hE (by rw [hEl]; exact k1)
  have hA' := kb (by rw [length_adrs]; native_decide) hA (by rw [length_adrs]; exact k2)
  have hH' := hH.keep fun bs hl hb ↦ kb (by rw [hl]; native_decide) hb (by rw [hl]; exact k3)
  have hy' : bytesOf st.data.dmem (r.off o) n = y := by
    rw [← hyl]
    exact bytesOf_of_bytesAt (kb (by omega) hy (by rw [hyl]; exact k4))
  refine call_then hpc hc.update (r.update_pre hpre hc' h0' h1' h2' (by native_decide) (by omega)
    (by omega) hH'.holds_some) fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hh, hout, hS⟩ := r.update_out h0' h1' h2' hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp' (by native_decide) (by native_decide)
    (by native_decide) hout
  have k := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
    (hd : o + bs.length ≤ 2736 ∨ 2736 + 344 ≤ o) (hb : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hc' (by native_decide) (by native_decide) hout ho hd hb
  have hP := hh x hH'.holds
  rw [hy'] at hP
  exact .done _ ⟨hpc',
    ⟨⟨hEl, hF2, hI2, hC2, RegIs.of_saved hS rfl (regIs_ptr hm h15),
      RegIs.of_saved hS rfl (regIs_ptr hm hbx), k (by omega) (by omega) hE'⟩,
      RegIs.of_saved hS rfl (regIs_ptr hm h14),
      k (by rw [length_adrs]; native_decide) (by rw [length_adrs]; native_decide) hA',
      ⟨_, Hasher.bytesAt_bytesOf (r.frame_mapped hpre hF2.2.2.2 (a := 2736) (n := 344)
        (by native_decide)).1, hP⟩⟩⟩

/-- **`b50`**: `finalize(200, 2736)`, the leaf's 32 bytes, its first 20 the leaf. -/
theorem stage51 (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {ends : List (List UInt8)}
    {m : MachineData} (h : Hashing r ends (r.pp ++ adrs 1 r.e 0 0 ++ ends.flatten) m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b51Offset ∧
      r.AtFold (wotsLeafHash r.pp r.e ends) st.data) ⟨m, r.pc b50Offset⟩ := by
  obtain ⟨⟨hEl, hF, hI, hC, h15, hbx, hE⟩, h14, hA, hH⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b50Offset + b50.length)).toBitVec
  refine blk r hp b50_in_code (List.cons_ne_nil _ _) run_b50 hwf (fun _ _ ↦ rfl)
    (match_S hpre hF hbx h14 h15 _ _) fun st hm hpc ↦ ?_
  obtain ⟨hc', hI', hC'⟩ := keep_block hpre hF hI hC hm hwf rfl (by native_decide) (by native_decide)
  have h0 : Run.RegIs st.data .rdi (r.off 200) := regIs_ptr (o := 200) hm rfl
  have h1 : Run.RegIs st.data .rsi (r.off 2736) := regIs_ptr (o := 2736) hm rfl
  have hH' := hH.keep fun bs hl hb ↦
    r.bytesAt_kept hpre hm hwf (by rw [hl]; native_decide) hb (by rw [hl]; native_decide)
  refine call_then hpc hc.finalize (r.finalize_pre hpre hc' h0 h1 (by native_decide) (by native_decide)
    (by native_decide) hH'.holds_some) fun st' hpc' hsp hpost ↦ ?_
  obtain ⟨hf, hout, hS⟩ := r.finalize_out h0 h1 hpost
  obtain ⟨hF2, hI2, hC2⟩ := keep_call hpre hc' hI' hC' hS hsp (by native_decide) (by native_decide)
    (by native_decide) hout
  rw [finalize_eq hH'.holds] at hf
  have hleaf : wotsLeafHash r.pp r.e ends = (hashBytes (r.pp ++ adrs 1 r.e 0 0 ++
      ends.flatten)).take 20 := rfl
  exact .done _ ⟨hpc'.trans (by rw [b50_next]),
    by rw [hleaf, List.length_take, length_hashBytes]; rfl, hF2, hI2, hC2,
    by rw [hleaf]; exact take_of_bytesAt hf 20⟩

end

end NativeRustcX64.XmssVerifyProof.Leaf

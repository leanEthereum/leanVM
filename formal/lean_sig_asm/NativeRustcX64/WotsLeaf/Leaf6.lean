module

public import NativeRustcX64.WotsLeaf.Leaf5

/-!
# The leaf: the output (x86-64)

The output's second byte `o1 = out + 1` (`Run.out1`): the 90 bytes of digits and leaf are copied
there by `memcpy` (`memcpy_pre_out`, `memcpy_out_out`, `Run.frameO_of_out_call`). `stage8`
(`b49`): the leaf's first 18 bytes copied after the digits, then that `memcpy`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

/-- Bytes inside known bytes of the frame. -/
theorem bytesAt_sub' {r : Run} {d : DataMem} {o : Nat} {bs : List UInt8}
    (h : BytesAt d (r.off o) bs) (i n : Nat) : BytesAt d (r.off (o + i)) ((bs.drop i).take n) :=
  fun j hj ↦ by
    simp only [List.length_take, List.length_drop] at hj
    rw [Run.off_add, Nat.add_assoc, ← Run.off_add, h (i + j) (by omega)]
    simp [List.getElem_take, List.getElem_drop]

/-- The output's second byte. -/
@[expose] def Run.out1 (r : Run) : BitVec 64 := r.outPtr + BitVec.ofNat 64 1

section
variable (r : Run) [Labels]

theorem Run.out1_toNat (hpre : r.Pre) : r.out1.toNat = r.outPtr.toNat + 1 := by
  obtain ⟨-, hnw, -⟩ := r.pre_out hpre
  unfold NoWrap at hnw
  unfold Run.out1
  rw [Sym.toNat_add_ofNat _ _ (by omega)]

theorem Run.nowrap_out1 (hpre : r.Pre) : NoWrap r.out1 90 := by
  obtain ⟨-, hnw, -⟩ := r.pre_out hpre
  unfold NoWrap at hnw ⊢
  rw [r.out1_toNat hpre]
  omega

theorem Run.inRange_out1 (hpre : r.Pre) {p : BitVec 64} (h : InRange r.out1 90 p) :
    InRange r.outPtr 91 p := by
  obtain ⟨-, hnw, -⟩ := r.pre_out hpre
  rw [Sym.inRange_iff (r.nowrap_out1 hpre), r.out1_toNat hpre] at h
  rw [Sym.inRange_iff hnw]
  omega

theorem Run.apart_off_out1 (hpre : r.Pre) {a n : Nat} (ha : a + n ≤ 3688) :
    Apart (r.off a) n r.out1 90 := by
  have := r.apart_off_ext hpre ha (r.pre_out hpre).2.2
  unfold Apart at this ⊢
  rw [r.out1_toNat hpre]
  omega

theorem Run.apart_out1_ret (hpre : r.Pre) {m : MachineData} (hc : r.AtCall m) :
    Apart r.out1 90 (rspOf m) 8 := by
  have h := r.apart_below hpre hc (N := 0) (Nat.zero_le _) (r.pre_out hpre).2.2
  have e : stackBelow m 0 = rspOf m := by simp [stackBelow]
  rw [e] at h
  unfold Apart at h ⊢
  rw [r.out1_toNat hpre]
  omega

theorem Run.mapped_out1 (hpre : r.Pre) {d : DataMem} (hk : Kept r.m0.dmem d) :
    Mapped d r.out1 90 := fun i hi ↦ by
  have := (r.pre_out hpre).1 (1 + i) (by omega)
  rw [← addr_add'] at this
  exact hk _ this

end

section
variable {r : Run} [Labels]

/-- **`memcpy(out + 1, a, 90)`'s precondition**, the source in the frame. -/
theorem memcpy_pre_out (hpre : r.Pre) {m : MachineData} (hc : r.AtCall m) {b : Nat}
    (h0 : reg m .rdi = r.out1) (h1 : Run.RegIs m .rsi (r.off b)) (h2 : (reg m .rdx).toNat = 90)
    (hb : b + 90 ≤ 3688) : MemcpyPre m := by
  simp only [MemcpyPre]
  rw [h2, h0, show reg m .rsi = r.off b from h1]
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hc.2.2.2 hb
  exact ⟨r.stackOk hpre hc (Nat.zero_le _), r.mapped_out1 hpre hc.2.2.2, m2, r.nowrap_out1 hpre, w2,
    (r.apart_off_out1 hpre hb).symm, r.apart_out1_ret hpre hc⟩

omit [Labels] in
/-- **After `memcpy(out + 1, b, 90)`**. -/
theorem memcpy_out_out {m m' : MachineData} {b : Nat} (h0 : reg m .rdi = r.out1)
    (h1 : Run.RegIs m .rsi (r.off b)) (h2 : (reg m .rdx).toNat = 90) (h : MemcpyPost m m') :
    BytesAt m'.dmem r.out1 (bytesOf m.dmem (r.off b) 90) ∧
      SameOutside m.dmem m'.dmem (InRange r.out1 90) ∧ Saved m m' := by
  simp only [MemcpyPost] at h
  rw [h2, h0, show reg m .rsi = r.off b from h1] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **The invariant with the output** after a call that changed the output's second byte on. -/
theorem Run.frameO_of_out_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m)
    (hS : Saved m m') (hsp : rspOf m' = rspOf m + 8#64)
    (hout : SameOutside m.dmem m'.dmem (InRange r.out1 90)) : r.FrameO m' := by
  unfold Run.FrameO
  refine ⟨hsp.trans hc.1, ?_, ?_, fun p h ↦ hS.2 p (hc.2.2.2 p h)⟩
  · refine bytesAt_of_sameOutside hc.2.1 hout fun i hi ↦ ?_
    rw [length_savedBytes] at hi
    exact Apart.not_inRange (r.apart_off_out1 hpre (a := 3640) (n := 48) (by decide))
      (by unfold NoWrap; have := r.base_toNat hpre; have := r.off_toNat hpre (a := 3640) (by decide); omega)
      (r.nowrap_out1 hpre) hi
  · intro p hp
    have hp1 : ¬InRange r.out1 90 p := fun h ↦ hp (Or.inl (r.inRange_out1 hpre h))
    rw [hout p hp1]
    exact hc.2.2.1 p fun h ↦ hp (Or.inr h)

end

theorem take18 (D : List UInt8) :
    D.take 18 = D.take 8 ++ ((D.drop 8).take 8 ++ (D.drop 16).take 2) := by
  rw [show 18 = 8 + 10 from rfl, List.take_add, show 10 = 8 + 2 from rfl, List.take_add,
    List.drop_drop]

section
variable [Host] {r : Run}

/-- **`b49`**: the leaf's first 18 bytes after the digits, then the 90 bytes copied to the
output's second byte. -/
theorem stage8 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x D : List UInt8} {m : MachineData} (hF : r.Frame m) (hK : r.LeafK x m)
    (hb : Run.RegIs m .rbx (r.off 2344)) (hx : BytesAt m.dmem (r.off 2344) x)
    (hD : BytesAt m.dmem (r.off 1016) D) (hDl : D.length = 32) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b50Offset) ∧ r.FrameO st.data ∧
        Run.RegIs st.data .r14 r.outPtr ∧ BytesAt st.data.dmem r.out1 (x ++ D.take 18))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b49Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b49_in_code (List.cons_ne_nil _ _) run_b49 hF
    ⟨hK.r12, hb.trans (eval_ptr' 2344).symm, trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hK1 := hK.of_block hpre hm1 hwf1 (by decide) rfl
  have hlen := hK.len
  have h0 : reg st1.data .rdi = r.out1 := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_word' hK.out, ptrWord]
    rfl
  have h1 : Run.RegIs st1.data .rsi (r.off 2344) := (hm1.regs .rsi _ rfl).trans (eval_ptr' 2344)
  have h2 : (reg st1.data .rdx).toNat = 90 := regIs_toNat' (hm1.regs .rdx _ rfl) (by decide)
  have hx1 : BytesAt st1.data.dmem (r.off 2344) x :=
    r.bytesAt_kept hpre hm1 hwf1 (by omega) hx (by rw [hlen]; decide)
  have hleaf : BytesAt st1.data.dmem (r.off 2416) (D.take 18) := by
    have e0 := regs0' (r := r) m (fun _ ↦ 0)
      (Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b49Offset +
        NativeRustcX64.Sphincs.WotsLeaf.b49.length)).toBitVec
    rw [take18]
    refine bytesAt_cat' (n := 8) (by simp [hDl]) ?_ (bytesAt_cat' (n := 8) (by simp [hDl]) ?_ ?_)
    · exact frame_write_load hm1 e0 (o := 2416) (o' := 1016) (n := 8) (by decide)
        (by decide +kernel) (by simp [hDl]) (by decide) (take_of_bytesAt hD 8)
    · exact frame_write_load hm1 e0 (o := 2424) (o' := 1024) (n := 8) (by decide)
        (by decide +kernel) (by simp [hDl]) (by decide) (bytesAt_sub' hD 8 8)
    · exact frame_write_tz hm1 e0 (o := 2432) (o' := 1032) (n := 2) (by decide) (w := .W16) rfl
        (by decide) (by decide +kernel) (by simp [hDl]) (by decide) (bytesAt_sub' hD 16 2)
  have hcat : BytesAt st1.data.dmem (r.off 2344) (x ++ D.take 18) :=
    bytesAt_cat' (n := 72) hlen hx1 hleaf
  have hcl : (x ++ D.take 18).length = 90 := by simp [hDl, hlen]
  refine Eventually.bind (Spec.apply hc.1 hpc1.1
    (memcpy_pre_out hpre hc1 h0 h1 h2 (by decide))) fun st2 h' ↦ ?_
  obtain ⟨hB, hout, hS⟩ := memcpy_out_out h0 h1 h2 h'.2.2
  refine .done _ ⟨?_, r.frameO_of_out_call hpre hc1 hS h'.2.1 hout,
    regIs_of_saved' (x := .r14) rfl (by
      show reg st1.data .r14 = r.outPtr
      rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ rfl]
      show (r.env _ _ _).load 0 216 8 = _
      rw [load_word' hK.out, ptrWord]) hS, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b49_next
  · rw [bytesOf_eq hcat hcl] at hB
    exact hB

end

end

end NativeRustcX64.WotsLeafProof

module

public import NativeRustcX64.XmssVerify.Chains.StepTail

/-!
# A chain's step on x86-64, its middle: the inlined `finalize`'s copies

From the hasher at `1136` (its state zero, `P | A | V` buffered at `1336`, `buf_len` 42 at `1472`
before the value's count): `b33`, `b29`, `b37` count `buf_len` to 62 and copy the hasher's zero
state to `440` (`seg_b33`); `b38`, `b39` zero the block at `304` (`seg_b38`); `b40` copies the
62 buffered bytes there (`seg_b40`); then `b41`.
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

variable [Host] {r : Run}

public section

/-- **`b40`**: the 62 buffered bytes copied to the zeroed block; then `b41`. -/
theorem seg_b40 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h56 : r.WordAt m 56 (j + 1).toUInt64)
    (h15 : Run.RegIs m .r15 (r.off 304)) (h13 : Run.RegIs m .r13 (r.off 1336))
    (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 62))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (hbx : Run.RegIs m .rbx (r.off 440))
    (hbp : Run.RegIs m .rbp (Labels.label "memset").toBitVec)
    (hZ : BytesAt m.dmem (r.off 440) (List.replicate 200 0))
    (hK0 : BytesAt m.dmem (r.off 304) (List.replicate 136 0))
    (hB : BytesAt m.dmem (r.off 1336) T) (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b40Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b41Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b41Offset).toBitVec)
    (k := [(.r15, .ptr 0 304), (.r13, .ptr 0 1336), (.r14, .lit 62), (.r12, .label "memcpy")])
    ⟨known_ptr h15, known_ptr h13, known_lit h14, h12, trivial⟩
  refine blk r hp b40_in_code (List.cons_ne_nil _ _) run_b40 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm' hwf (by native_decide) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm' hwf ho h hn
  have hZ' := kept (by len_tac) hZ (by native_decide)
  have hB' := kept (by omega) hB (by rw [hT]; native_decide)
  have hK0' := kept (by len_tac) hK0 (by native_decide)
  have h56' := kept (by simp [NativeRustc.length_wordBytes]) h56
    (by rw [NativeRustc.length_wordBytes]; native_decide)
  have h0 : Run.RegIs st.data .rdi (r.off 304) := regIs_ptr hm' rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1336) := regIs_ptr hm' rfl
  have h2 := toNat_of_lit hm' (y := .rdx) (c := 62) rfl (by native_decide)
  refine call_then hpc hc.memcpy (r.memcpy_pre hpre hK1.1 h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hc2, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 304) (n := 62)
    (by unfold Scratch; omega) (by native_decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (hd : o + bs.length ≤ 304 ∨ 366 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 304) (n := 62) (by unfold Scratch; omega) (by native_decide) hout ho hd h
  have hT2 : BytesAt st2.data.dmem (r.off 304) T := copy_slice (c := 0) hc2 (by omega) hB'
  have hz : BytesAt st2.data.dmem (r.off 366) (List.replicate 74 0) := by
    have := BytesAt.slice hK0' 62 74
    rw [Run.off_add, List.drop_replicate, List.take_replicate] at this
    exact kept2 (by len_tac) (by len_tac) this
  exact pc_at (a := r.pc b41Offset) (by rw [hpc2]; rfl)
    (seg_b41 hp hc hpre hx hE hj hT hK2 (kept2 (by simp [NativeRustc.length_wordBytes])
        (by simp [NativeRustc.length_wordBytes]) h56')
      (RegIs.of_saved hS rfl (regIs_lit hm' (y := .r14) rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl hbx))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl hbp))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm' rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm' rfl))
      (kept2 (by len_tac) (by len_tac) hZ') (BytesAt.cat hT2 hz (by omega)) cont)

/-- **`b38`, `b39`**: the block at `304` zeroed (`memset` through the GOT); then `b40`. -/
theorem seg_b38 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h56 : r.WordAt m 56 (j + 1).toUInt64)
    (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 62))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h13 : Run.RegIs m .r13 (r.off 1336)) (hbx : Run.RegIs m .rbx (r.off 440))
    (hZ : BytesAt m.dmem (r.off 440) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 1336) T) (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b38Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b40Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b40Offset).toBitVec)
    (k := [(.rbx, .ptr 0 440), (.r13, .ptr 0 1336), (.r14, .lit 62), (.r12, .label "memcpy")])
    ⟨known_ptr hbx, known_ptr h13, known_lit h14, h12, trivial⟩
  refine blk r hp b38_in_code (List.cons_ne_nil _ _) run_b38 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b39Offset) ((pc_false hpc).trans rfl) ?_
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) (exec_after run_b38 run_b39) hwf
    (fun _ _ ↦ rfl) hm1 fun st2 hm2 hpc2 ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm2 hwf (by native_decide) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm2 hwf ho h hn
  have hZ' := kept (by len_tac) hZ (by native_decide)
  have hB' := kept (by omega) hB (by rw [hT]; native_decide)
  have h56' := kept (by simp [NativeRustc.length_wordBytes]) h56
    (by rw [NativeRustc.length_wordBytes]; native_decide)
  have h0 : Run.RegIs st2.data .rdi (r.off 304) := regIs_ptr hm2 rfl
  have h1 := toNat_of_lit hm2 (y := .rsi) (c := 0) rfl (by native_decide)
  have h2 := toNat_of_lit hm2 (y := .rdx) (c := 136) rfl (by native_decide)
  refine call_then hpc2 hc.memset (r.memset_pre hpre hK1.1 h0 h2 (by native_decide))
    fun st3 hpc3 hrsp3 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [h1] at hz
  have hK3 := Keep.of_call hpre hx hE hK1 hS hrsp3 (a := 304) (n := 136)
    (by unfold Scratch; omega) (by native_decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (hd : o + bs.length ≤ 304 ∨ 440 ≤ o) (h : BytesAt st2.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 304) (n := 136) (by unfold Scratch; omega) (by native_decide) hout
      ho hd h
  exact pc_at (a := r.pc b40Offset) (by rw [hpc3]; rfl)
    (seg_b40 hp hc hpre hx hE hj hT hK3 (kept2 (by simp [NativeRustc.length_wordBytes])
        (by simp [NativeRustc.length_wordBytes]) h56')
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r15) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .r14) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .rbx) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .rbp) hm2 rfl))
      (kept2 (by len_tac) (by len_tac) hZ') hz (kept2 (by omega) (by omega) hB') cont)

/-- **`b33`, `b29`, `b37`**: the hasher's `buf_len` 62, its zero state copied to `440`; then
`b38`. -/
theorem seg_b33 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 62) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h56 : r.WordAt m 56 (j + 1).toUInt64)
    (hbp : Run.RegIs m .rbp (BitVec.ofNat 64 20)) (h15 : Run.RegIs m .r15 (BitVec.ofNat 64 20))
    (h13 : Run.RegIs m .r13 (r.off 1336))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h1472 : BytesAt m.dmem (r.off 1472) ((List.range 8).map (byteOf (BitVec.ofNat 64 42))))
    (hC0 : BytesAt m.dmem (r.off 1136) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 1336) T) (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b33Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b38Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b38Offset).toBitVec)
    (k := [(.rbp, .lit 20), (.r15, .lit 20), (.r13, .ptr 0 1336), (.r12, .label "memcpy")])
    ⟨known_lit hbp, known_lit h15, known_ptr h13, h12, trivial⟩) rfl h1472
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) run_b33 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b29Offset) ((pc_true hpc).trans (labelAt r hp b29_in_code rfl)) ?_
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) (exec_after run_b33 run_b29) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b37Offset) ((pc_true hpc2).trans (labelAt r hp b37_in_code rfl)) ?_
  refine blk r hp b37_in_code (List.cons_ne_nil _ _) (exec_after run_b29 run_b37) hwf
    (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hK3 := KeepC.of_block hpre hx hE hK hm3 hwf (by native_decide) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm3 hwf ho h hn
  have hC0' := kept (by len_tac) hC0 (by native_decide)
  have hB' := kept (by omega) hB (by rw [hT]; native_decide)
  have h56' := kept (by simp [NativeRustc.length_wordBytes]) h56
    (by rw [NativeRustc.length_wordBytes]; native_decide)
  have h0 : Run.RegIs st3.data .rdi (r.off 440) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .rsi (r.off 1136) := regIs_ptr hm3 rfl
  have h2 := toNat_of_lit hm3 (y := .rdx) (c := 200) rfl (by native_decide)
  refine call_then hpc3 hc.memcpy (r.memcpy_pre hpre hK3.1 h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st4 hpc4 hrsp4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS hrsp4 (a := 440) (n := 200)
    (by unfold Scratch; omega) (by native_decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (hd : o + bs.length ≤ 440 ∨ 640 ≤ o) (h : BytesAt st3.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK3.1 (a := 440) (n := 200) (by unfold Scratch; omega) (by native_decide) hout
      ho hd h
  exact pc_at (a := r.pc b38Offset) (by rw [hpc4]; rfl)
    (seg_b38 hp hc hpre hx hE hj hT hK4 (kept2 (by simp [NativeRustc.length_wordBytes])
        (by simp [NativeRustc.length_wordBytes]) h56')
      (RegIs.of_saved hS rfl (regIs_lit (y := .r14) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .rbx) hm3 rfl))
      (copy_slice (c := 0) hc4 (by len_tac) hC0') (kept2 (by omega) (by omega) hB') cont)

end

end NativeRustcX64.XmssVerifyProof.Chains

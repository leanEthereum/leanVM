module

public import NativeRustcArm.XmssVerify.Chains.StepTail

/-!
# A chain's step, its middle: the value absorbed

From hasher A holding `P | A` (42 bytes, its state zero) and the step's value at `6112`: `b21`,
`b17`, `b24`, `b26`, `b27`, `b28` count the address, end its copy loop and copy the value into A's
buffer after its 42 bytes (`seg_b21`); then `StepTail`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

public section

variable [NativeRustcArm.Host] {r : Run}

/-- **`b21`, `b17`, `b24`, `b26`, `b27`, `b28`**: A's `buf_len` 42, the step's value copied into
A's buffer after its 42 bytes; then `b29`. -/
theorem seg_b21 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {pos i : Nat}
    (hpos : pos ≤ 2) {PA v : List UInt8} (hPA : PA.length = 42) (hv : v.length = 20)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) (h25 : Run.RegIs m .X25 (BitVec.ofNat 64 22))
    (hL : BytesAt m.dmem (r.off 3192) ((List.range 8).map (byteOf (BitVec.ofNat 64 20))))
    (hA0 : BytesAt m.dmem (r.off 2856) (List.replicate 200 0))
    (hApa : BytesAt m.dmem (r.off 3056) PA) (hval : BytesAt m.dmem (r.off 6112) v)
    (cont : StepCont r x E pos i (PA ++ v) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b21Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := [(.X21, .lit 22), (.X25, .lit 22)])
    ⟨known_lit h21, known_lit h25, trivial⟩) rfl hL
  refine blk r hp b21_in_code (List.cons_ne_nil _ _) run_b21 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b17Offset) ((pc_true hpc).trans (labelAt r hp b17_in_code rfl)) ?_
  refine blk r hp b17_in_code (List.cons_ne_nil _ _) (exec_after run_b21 run_b17) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b24Offset) ((pc_true hpc2).trans (labelAt r hp b24_in_code rfl)) ?_
  refine blk r hp b24_in_code (List.cons_ne_nil _ _) (exec_after run_b17 run_b24) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b26Offset) (hpc3.trans (labelAt r hp b26_in_code rfl)) ?_
  refine blk r hp b26_in_code (List.cons_ne_nil _ _) (exec_after run_b24 run_b26) hwf hm3
    fun st4 hm4 hpc4 ↦ ?_
  refine pc_at (a := r.pc b27Offset) ((pc_false hpc4).trans rfl) ?_
  refine blk r hp b27_in_code (List.cons_ne_nil _ _) (exec_after run_b26 run_b27) hwf hm4
    fun st5 hm5 hpc5 ↦ ?_
  refine pc_at (a := r.pc b28Offset) ((pc_false hpc5).trans rfl) ?_
  refine blk r hp b28_in_code (List.cons_ne_nil _ _) (exec_after run_b27 run_b28) hwf hm5
    fun st6 hm6 hpc6 ↦ ?_
  have hK6 := Keep.of_block hpre hx hE hK hm6 hwf (by native_decide)
  have hL42 := frame_write_lit hm6 (o := 3192) (n := 8) (c := 42) (by native_decide) (by native_decide)
  have hA0' := r.bytesAt_kept hpre hm6 hwf (by len_tac) hA0 (by native_decide)
  have hApa' := r.bytesAt_kept hpre hm6 hwf (by omega) hApa (by rw [hPA]; native_decide)
  have hval' := r.bytesAt_kept hpre hm6 hwf (by omega) hval (by rw [hv]; native_decide)
  have h0 : Run.RegIs st6.data .X0 (r.off 3098) := regIs_ptr hm6 rfl
  have h1 : Run.RegIs st6.data .X1 (r.off 6112) := regIs_ptr hm6 rfl
  have h2 := x2_eq hm6 (c := 20) rfl (by native_decide)
  have h21' : Run.RegIs st6.data .X21 (BitVec.ofNat 64 20) := regIs_lit hm6 rfl
  have h25' : Run.RegIs st6.data .X25 (BitVec.ofNat 64 20) := regIs_lit hm6 rfl
  have hP6 := Pos.of_block hpre hm6 hwf rfl rfl (by native_decide) hP
  refine call_then hpc6 hc.memcpy (r.memcpy_pre hpre hK6.frame h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st7 hpc7 hpost ↦ ?_
  obtain ⟨hc7, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK7 := Keep.of_call hpre hx hE hK6 hS (a := 3098) (n := 20) (by unfold Scratch; omega)
    (by native_decide) hout
  have hv7 : BytesAt st7.data.dmem (r.off 3098) v := copy_slice (c := 0) hc7 (by omega) hval'
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6608)
      (hd : o + bs.length ≤ 3098 ∨ 3118 ≤ o) (h : BytesAt st6.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK6.frame (a := 3098) (n := 20) (by native_decide) (by native_decide) hout ho hd h
  exact pc_at (a := r.pc b29Offset) (by rw [hpc7]; rfl)
    (seg_b29 hp hc hpre hx hE hpos (by simp [hPA, hv]) hK7 (Pos.of_call hpre hK6.frame hS (a := 3098) (n := 20) (by unfold Scratch; omega)
        (by native_decide) hout hP6)
      (RegIs.of_saved hS rfl h21') (RegIs.of_saved hS rfl h25')
      (kept (by len_tac) (by len_tac) hL42) (kept (by len_tac) (by len_tac) hA0')
      (BytesAt.cat (kept (by omega) (by omega) hApa') hv7 (by omega)) cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

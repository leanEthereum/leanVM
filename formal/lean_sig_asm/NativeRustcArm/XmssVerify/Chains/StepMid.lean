module

public import NativeRustcArm.XmssVerify.Chains.StepTail

/-!
# A chain's step, its middle: the value absorbed

From hasher A holding `P | A` (40 bytes, its state zero) and the step's value at `4688`: `b21`,
`b17`, `b24`, `b26`, `b27`, `b28` count the address, end its copy loop and copy the value into A's
buffer after its 40 bytes (`seg_b21`); then `StepTail`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

public section

variable [NativeRustcArm.Host] {r : Run}

/-- **`b21`, `b17`, `b24`, `b26`, `b27`, `b28`**: A's `buf_len` 40, the step's value copied into
A's buffer after its 40 bytes; then `b29`. -/
theorem seg_b21 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {PA v : List UInt8} (hPA : PA.length = 40) (hv : v.length = 18)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hP : Pos m (pos + 1) i)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) (h28 : Run.RegIs m .X28 (BitVec.ofNat 64 22))
    (hL : BytesAt m.dmem (r.off 2304) ((List.range 8).map (byteOf (BitVec.ofNat 64 18))))
    (hA0 : BytesAt m.dmem (r.off 1968) (List.replicate 200 0))
    (hApa : BytesAt m.dmem (r.off 2168) PA) (hval : BytesAt m.dmem (r.off 4688) v)
    (cont : StepCont r x E pos i (PA ++ v) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b21Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := [(.X21, .lit 22), (.X28, .lit 22)])
    ⟨known_lit h21, known_lit h28, trivial⟩) rfl hL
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
  have hK6 := Keep.of_block hpre hx hE hK hm6 hwf (by decide +kernel)
  have hL40 := frame_write_lit hm6 (o := 2304) (n := 8) (c := 40) (by decide) (by decide +kernel)
  have hA0' := r.bytesAt_kept hpre hm6 hwf (by len_tac) hA0 (by decide +kernel)
  have hApa' := r.bytesAt_kept hpre hm6 hwf (by omega) hApa (by rw [hPA]; decide +kernel)
  have hval' := r.bytesAt_kept hpre hm6 hwf (by omega) hval (by rw [hv]; decide +kernel)
  have h0 : Run.RegIs st6.data .X0 (r.off 2208) := regIs_ptr hm6 rfl
  have h1 : Run.RegIs st6.data .X1 (r.off 4688) := regIs_ptr hm6 rfl
  have h2 := x2_eq hm6 (c := 18) rfl (by decide)
  have h21' : Run.RegIs st6.data .X21 (BitVec.ofNat 64 18) := regIs_lit hm6 rfl
  have h28' : Run.RegIs st6.data .X28 (BitVec.ofNat 64 18) := regIs_lit hm6 rfl
  have hP6 := Pos.of_block hm6 rfl rfl rfl hP
  refine call_then hpc6 hc.memcpy (r.memcpy_pre hpre hK6.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st7 hpc7 hpost ↦ ?_
  obtain ⟨hc7, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK7 := Keep.of_call hpre hx hE hK6 hS (a := 2208) (n := 18) (by unfold Scratch; omega)
    (by decide) hout
  have hv7 : BytesAt st7.data.dmem (r.off 2208) v := copy_slice (c := 0) hc7 (by omega) hval'
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5184)
      (hd : o + bs.length ≤ 2208 ∨ 2226 ≤ o) (h : BytesAt st6.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK6.frame (a := 2208) (n := 18) (by decide) (by decide) hout ho hd h
  exact pc_at (a := r.pc b29Offset) (by rw [hpc7]; rfl)
    (seg_b29 hp hc hpre hx hE hpos (by simp [hPA, hv]) hK7 (Pos.of_call hS hP6)
      (RegIs.of_saved hS rfl h21') (RegIs.of_saved hS rfl h28')
      (kept (by len_tac) (by len_tac) hL40) (kept (by len_tac) (by len_tac) hA0')
      (BytesAt.cat (kept (by omega) (by omega) hApa') hv7 (by omega)) cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

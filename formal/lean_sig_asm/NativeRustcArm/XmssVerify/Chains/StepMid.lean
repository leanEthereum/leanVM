module

public import NativeRustcArm.XmssVerify.Chains.StepTail

/-!
# A chain's step, its middle: the clone, the value, the state's copy back

From hasher A holding `P | A` (40 bytes, its state zero) and the step's value at `5024`: `b21`,
`b17`, `b24` clone A to `5080` (`seg_b21`), `b25` to `b29` copy the value into the clone's buffer
after its 40 bytes (`seg_b25`), `b30`, `b26`, `b33` copy the clone's zero state back into A
(`seg_b30`); then `b34`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

public section

variable [NativeRustcArm.Host] {r : Run}

/-- **`b30`, `b26`, `b33`**: the clone's `buf_len` 58, its zero state copied into A; then `b34`. -/
theorem seg_b30 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 18)) (h28 : Run.RegIs m .X28 (BitVec.ofNat 64 18))
    (hL : BytesAt m.dmem (r.off 5416) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))))
    (hC0 : BytesAt m.dmem (r.off 5080) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 5280) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b30Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := [(.X21, .lit 18), (.X28, .lit 18)])
    ⟨known_lit h21, known_lit h28, trivial⟩) rfl hL
  refine blk r hp b30_in_code (List.cons_ne_nil _ _) run_b30 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b26Offset) ((pc_true hpc).trans (labelAt r hp b26_in_code rfl)) ?_
  refine blk r hp b26_in_code (List.cons_ne_nil _ _) (exec_after run_b30 run_b26) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b33Offset) ((pc_true hpc2).trans (labelAt r hp b33_in_code rfl)) ?_
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) (exec_after run_b26 run_b33) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hK3 := Keep.of_block hpre hx hE hK hm3 hwf (by decide +kernel)
  have hC0' := r.bytesAt_kept hpre hm3 hwf (by len_tac) hC0 (by decide +kernel)
  have hB' := r.bytesAt_kept hpre hm3 hwf (by omega) hB (by rw [hT]; decide +kernel)
  have h0 : Run.RegIs st3.data .X0 (r.off 1960) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .X1 (r.off 5080) := regIs_ptr hm3 rfl
  have h2 := x2_eq hm3 (c := 200) rfl (by decide)
  have h22 : Run.RegIs st3.data .X22 (BitVec.ofNat 64 58) := regIs_lit hm3 rfl
  have hP3 := Pos.of_block hpre hm3 hwf rfl rfl (by decide +kernel) hP
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS (a := 1960) (n := 200) (by unfold Scratch; omega)
    (by decide) hout
  have hA4 : BytesAt st4.data.dmem (r.off 1960) (List.replicate 200 0) :=
    copy_slice (c := 0) hc4 (by len_tac) hC0'
  have hB4 := r.bytesAt_of_call hpre hK3.frame (a := 1960) (n := 200) (by decide) (by decide) hout
    (o := 5280) (by omega) (by omega) hB'
  exact pc_at (a := r.pc b34Offset) (by rw [hpc4]; rfl)
    (seg_b34 hp hc hpre hx hE hpos hT hK4
      (Pos.of_call hpre hK3.frame hS (by decide) (by decide) (by decide) hout hP3)
      (RegIs.of_saved hS rfl h22) hA4 hB4 cont)

/-- **`b25` to `b29`**: the step's value copied into the clone's buffer after its 40 bytes; then
`b30`. -/
theorem seg_b25 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {PA v : List UInt8} (hPA : PA.length = 40) (hv : v.length = 18)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (hL : BytesAt m.dmem (r.off 5416) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))))
    (hC0 : BytesAt m.dmem (r.off 5080) (List.replicate 200 0))
    (hCpa : BytesAt m.dmem (r.off 5280) PA) (hval : BytesAt m.dmem (r.off 5024) v)
    (cont : StepCont r x E pos i (PA ++ v) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b25Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := []) trivial) rfl hL
  refine blk r hp b25_in_code (List.cons_ne_nil _ _) run_b25 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b27Offset) (hpc.trans (labelAt r hp b27_in_code rfl)) ?_
  refine blk r hp b27_in_code (List.cons_ne_nil _ _) (exec_after run_b25 run_b27) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b28Offset) ((pc_false hpc2).trans rfl) ?_
  refine blk r hp b28_in_code (List.cons_ne_nil _ _) (exec_after run_b27 run_b28) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b29Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) (exec_after run_b28 run_b29) hwf hm3
    fun st4 hm4 hpc4 ↦ ?_
  have hK4 := Keep.of_block hpre hx hE hK hm4 hwf (by decide +kernel)
  have hL' := frame_write_lit hm4 (o := 5416) (n := 8) (c := 40) (by decide) (by decide +kernel)
  have hC0' := r.bytesAt_kept hpre hm4 hwf (by len_tac) hC0 (by decide +kernel)
  have hCpa' := r.bytesAt_kept hpre hm4 hwf (by omega) hCpa (by rw [hPA]; decide +kernel)
  have hval' := r.bytesAt_kept hpre hm4 hwf (by omega) hval (by rw [hv]; decide +kernel)
  have h0 : Run.RegIs st4.data .X0 (r.off 5320) := regIs_ptr hm4 rfl
  have h1 : Run.RegIs st4.data .X1 (r.off 5024) := regIs_ptr hm4 rfl
  have h2 := x2_eq hm4 (c := 18) rfl (by decide)
  have h21 : Run.RegIs st4.data .X21 (BitVec.ofNat 64 18) := regIs_lit hm4 rfl
  have h28 : Run.RegIs st4.data .X28 (BitVec.ofNat 64 18) := regIs_lit hm4 rfl
  have hP4 := Pos.of_block hpre hm4 hwf rfl rfl (by decide +kernel) hP
  refine call_then hpc4 hc.1 (r.memcpy_pre hpre hK4.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st5 hpc5 hpost ↦ ?_
  obtain ⟨hc5, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK5 := Keep.of_call hpre hx hE hK4 hS (a := 5320) (n := 18) (by unfold Scratch; omega)
    (by decide) hout
  have hv5 : BytesAt st5.data.dmem (r.off 5320) v := copy_slice (c := 0) hc5 (by omega) hval'
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5664)
      (hd : o + bs.length ≤ 5320 ∨ 5338 ≤ o) (h : BytesAt st4.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK4.frame (a := 5320) (n := 18) (by decide) (by decide) hout ho hd h
  exact pc_at (a := r.pc b30Offset) (by rw [hpc5]; rfl)
    (seg_b30 hp hc hpre hx hE hpos (by simp [hPA, hv]) hK5
      (Pos.of_call hpre hK4.frame hS (by decide) (by decide) (by decide) hout hP4)
      (RegIs.of_saved hS rfl h21) (RegIs.of_saved hS rfl h28)
      (kept (by len_tac) (by len_tac) hL') (kept (by len_tac) (by len_tac) hC0')
      (BytesAt.cat (kept (by omega) (by omega) hCpa') hv5 (by omega)) cont)

/-- **`b21`, `b17`, `b24`**: A's `buf_len` 40, A cloned to `5080`; then `b25`. -/
theorem seg_b21 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {PA v : List UInt8} (hPA : PA.length = 40) (hv : v.length = 18)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hP : Pos r m (pos + 1) i)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 22)) (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 22))
    (hL : BytesAt m.dmem (r.off 2296) ((List.range 8).map (byteOf (BitVec.ofNat 64 18))))
    (hA0 : BytesAt m.dmem (r.off 1960) (List.replicate 200 0))
    (hApa : BytesAt m.dmem (r.off 2160) PA) (hval : BytesAt m.dmem (r.off 5024) v)
    (cont : StepCont r x E pos i (PA ++ v) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b21Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := [(.X21, .lit 22), (.X22, .lit 22)])
    ⟨known_lit h21, known_lit h22, trivial⟩) rfl hL
  refine blk r hp b21_in_code (List.cons_ne_nil _ _) run_b21 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b17Offset) ((pc_true hpc).trans (labelAt r hp b17_in_code rfl)) ?_
  refine blk r hp b17_in_code (List.cons_ne_nil _ _) (exec_after run_b21 run_b17) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b24Offset) ((pc_true hpc2).trans (labelAt r hp b24_in_code rfl)) ?_
  refine blk r hp b24_in_code (List.cons_ne_nil _ _) (exec_after run_b17 run_b24) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hK3 := Keep.of_block hpre hx hE hK hm3 hwf (by decide +kernel)
  have hL40 := frame_write_lit hm3 (o := 2296) (n := 8) (c := 40) (by decide) (by decide +kernel)
  have hA0' := r.bytesAt_kept hpre hm3 hwf (by len_tac) hA0 (by decide +kernel)
  have hApa' := r.bytesAt_kept hpre hm3 hwf (by omega) hApa (by rw [hPA]; decide +kernel)
  have hval' := r.bytesAt_kept hpre hm3 hwf (by omega) hval (by rw [hv]; decide +kernel)
  have h0 : Run.RegIs st3.data .X0 (r.off 5080) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .X1 (r.off 1960) := regIs_ptr hm3 rfl
  have h2 := x2_eq hm3 (c := 344) rfl (by decide)
  have hP3 := Pos.of_block hpre hm3 hwf rfl rfl (by decide +kernel) hP
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS (a := 5080) (n := 344) (by unfold Scratch; omega)
    (by decide) hout
  have hval4 := r.bytesAt_of_call hpre hK3.frame (a := 5080) (n := 344) (by decide) (by decide)
    hout (o := 5024) (by omega) (by omega) hval'
  exact pc_at (a := r.pc b25Offset) (by rw [hpc4]; rfl)
    (seg_b25 hp hc hpre hx hE hpos hPA hv hK4
      (Pos.of_call hpre hK3.frame hS (by decide) (by decide) (by decide) hout hP3)
      (copy_slice (c := 336) hc4 (by len_tac) hL40) (copy_slice (c := 0) hc4 (by len_tac) hA0')
      (copy_slice (c := 200) hc4 (by omega) hApa') hval4 cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

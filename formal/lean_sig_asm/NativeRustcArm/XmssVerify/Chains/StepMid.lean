module

public import NativeRustcArm.XmssVerify.Chains.StepTail

/-!
# A chain's step, its middle: the clone, the payload, the state's copy back

From hasher B holding `P | A` (32 bytes, its state zero) and the payload at `3768`: `b26`, `b22`,
`b29` clone B to `3800` (`seg_b26`), `b30` to `b34` copy the payload into the clone's buffer
(`seg_b30`), `b35`, `b31`, `b38` copy the clone's zero state back into B (`seg_b35`); then `b39`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

public section

variable [NativeRustcArm.Host] {r : Run}

/-- **`b35`, `b31`, `b38`**: the clone's `buf_len` 64, its zero state copied into B; then
`b39`. -/
theorem seg_b35 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hR : Regs m (pos + 1) i)
    (h20 : Run.RegIs m .X20 (r.off 3768)) (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 32))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 32)) (h26 : Run.RegIs m .X26 (BitVec.ofNat 64 32))
    (hL : BytesAt m.dmem (r.off 4136) ((List.range 8).map (byteOf (BitVec.ofNat 64 32))))
    (hC0 : BytesAt m.dmem (r.off 3800) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 4000) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b35Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK
    (k := [(.X20, .ptr 0 3768), (.X21, .lit 32), (.X22, .lit 32), (.X26, .lit 32)])
    ⟨known_ptr h20, known_lit h21, known_lit h22, known_lit h26, trivial⟩) rfl hL
  refine blk r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b31Offset) ((pc_true hpc).trans (labelAt r hp b31_in_code rfl)) ?_
  refine blk r hp b31_in_code (List.cons_ne_nil _ _) (exec_after run_b35 run_b31) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b38Offset) ((pc_true hpc2).trans (labelAt r hp b38_in_code rfl)) ?_
  refine blk r hp b38_in_code (List.cons_ne_nil _ _) (exec_after run_b31 run_b38) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hK3 := Keep.of_block hpre hx hE hK hm3 hwf (by decide +kernel)
  have hC0' := r.bytesAt_kept hpre hm3 hwf (by len_tac) hC0 (by decide +kernel)
  have hB' := r.bytesAt_kept hpre hm3 hwf (by omega) hB (by rw [hT]; decide +kernel)
  have h0 : Run.RegIs st3.data .X0 (r.off 1616) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .X1 (r.off 3800) := regIs_ptr hm3 rfl
  have h2 := x2_eq hm3 (c := 200) rfl (by decide)
  have h22' : Run.RegIs st3.data .X22 (BitVec.ofNat 64 64) := regIs_lit hm3 rfl
  have hR3 := Regs.of_block hm3 rfl rfl hR
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS (a := 1616) (n := 200) (by unfold Scratch; omega)
    (by decide) hout
  have hA4 : BytesAt st4.data.dmem (r.off 1616) (List.replicate 200 0) :=
    copy_slice (c := 0) hc4 (by len_tac) hC0'
  have hB4 := r.bytesAt_of_call hpre hK3.1 (a := 1616) (n := 200) (by decide) (by decide) hout
    (o := 4000) (by omega) (by omega) hB'
  exact pc_at (a := r.pc b39Offset) (by rw [hpc4]; rfl)
    (seg_b39 hp hc hpre hx hE hpos hT hK4 (Regs.of_saved hS hR3) (RegIs.of_saved hS rfl h22')
      hA4 hB4 cont)

/-- **`b30` to `b34`**: the payload copied into the clone's buffer after its 32 bytes; then
`b35`. -/
theorem seg_b30 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {PA pay : List UInt8} (hPA : PA.length = 32) (hpay : pay.length = 32)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hR : Regs m (pos + 1) i)
    (hL : BytesAt m.dmem (r.off 4136) ((List.range 8).map (byteOf (BitVec.ofNat 64 32))))
    (hC0 : BytesAt m.dmem (r.off 3800) (List.replicate 200 0))
    (hCpa : BytesAt m.dmem (r.off 4000) PA) (hP : BytesAt m.dmem (r.off 3768) pay)
    (cont : StepCont r x E pos i (PA ++ pay) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b30Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := []) trivial) rfl hL
  refine blk r hp b30_in_code (List.cons_ne_nil _ _) run_b30 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b32Offset) (hpc.trans (labelAt r hp b32_in_code rfl)) ?_
  refine blk r hp b32_in_code (List.cons_ne_nil _ _) (exec_after run_b30 run_b32) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b33Offset) ((pc_false hpc2).trans rfl) ?_
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) (exec_after run_b32 run_b33) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b34Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) (exec_after run_b33 run_b34) hwf hm3
    fun st4 hm4 hpc4 ↦ ?_
  have hK4 := Keep.of_block hpre hx hE hK hm4 hwf (by decide +kernel)
  have hL' := frame_write_lit hm4 (o := 4136) (n := 8) (c := 32) (by decide) (by decide +kernel)
  have hC0' := r.bytesAt_kept hpre hm4 hwf (by len_tac) hC0 (by decide +kernel)
  have hCpa' := r.bytesAt_kept hpre hm4 hwf (by omega) hCpa (by rw [hPA]; decide +kernel)
  have hP' := r.bytesAt_kept hpre hm4 hwf (by omega) hP (by rw [hpay]; decide +kernel)
  have h0 : Run.RegIs st4.data .X0 (r.off 4032) := regIs_ptr hm4 rfl
  have h1 : Run.RegIs st4.data .X1 (r.off 3768) := regIs_ptr hm4 rfl
  have h2 := x2_eq hm4 (c := 32) rfl (by decide)
  have h20 : Run.RegIs st4.data .X20 (r.off 3768) := regIs_ptr hm4 rfl
  have h21 : Run.RegIs st4.data .X21 (BitVec.ofNat 64 32) := regIs_lit hm4 rfl
  have h22 : Run.RegIs st4.data .X22 (BitVec.ofNat 64 32) := regIs_lit hm4 rfl
  have h26 : Run.RegIs st4.data .X26 (BitVec.ofNat 64 32) := regIs_lit hm4 rfl
  have hR4 := Regs.of_block hm4 rfl rfl hR
  refine call_then hpc4 hc.1 (r.memcpy_pre hpre hK4.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st5 hpc5 hpost ↦ ?_
  obtain ⟨hc5, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK5 := Keep.of_call hpre hx hE hK4 hS (a := 4032) (n := 32) (by unfold Scratch; omega)
    (by decide) hout
  have hp5 : BytesAt st5.data.dmem (r.off 4032) pay := copy_slice (c := 0) hc5 (by omega) hP'
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4784)
      (hd : o + bs.length ≤ 4032 ∨ 4064 ≤ o) (h : BytesAt st4.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK4.1 (a := 4032) (n := 32) (by decide) (by decide) hout ho hd h
  exact pc_at (a := r.pc b35Offset) (by rw [hpc5]; rfl)
    (seg_b35 hp hc hpre hx hE hpos (by simp [hPA, hpay]) hK5 (Regs.of_saved hS hR4)
      (RegIs.of_saved hS rfl h20) (RegIs.of_saved hS rfl h21) (RegIs.of_saved hS rfl h22)
      (RegIs.of_saved hS rfl h26) (kept (by len_tac) (by len_tac) hL')
      (kept (by len_tac) (by len_tac) hC0')
      (BytesAt.cat (kept (by omega) (by omega) hCpa') hp5 (by omega)) cont)

/-- **`b26`, `b22`, `b29`**: B's `buf_len` 32, B cloned to `3800`; then `b30`. -/
theorem seg_b26 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {PA pay : List UInt8} (hPA : PA.length = 32) (hpay : pay.length = 32)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hR : Regs m (pos + 1) i)
    (h20 : Run.RegIs m .X20 (r.off 4528)) (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 16))
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 16))
    (hL : BytesAt m.dmem (r.off 1952) ((List.range 8).map (byteOf (BitVec.ofNat 64 16))))
    (hB0 : BytesAt m.dmem (r.off 1616) (List.replicate 200 0))
    (hBpa : BytesAt m.dmem (r.off 1816) PA) (hP : BytesAt m.dmem (r.off 3768) pay)
    (cont : StepCont r x E pos i (PA ++ pay) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b26Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK
    (k := [(.X20, .ptr 0 4528), (.X21, .lit 16), (.X22, .lit 16)])
    ⟨known_ptr h20, known_lit h21, known_lit h22, trivial⟩) rfl hL
  refine blk r hp b26_in_code (List.cons_ne_nil _ _) run_b26 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b22Offset) ((pc_true hpc).trans (labelAt r hp b22_in_code rfl)) ?_
  refine blk r hp b22_in_code (List.cons_ne_nil _ _) (exec_after run_b26 run_b22) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b29Offset) ((pc_true hpc2).trans (labelAt r hp b29_in_code rfl)) ?_
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) (exec_after run_b22 run_b29) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hK3 := Keep.of_block hpre hx hE hK hm3 hwf (by decide +kernel)
  have hL32 := frame_write_lit hm3 (o := 1952) (n := 8) (c := 32) (by decide) (by decide +kernel)
  have hB0' := r.bytesAt_kept hpre hm3 hwf (by len_tac) hB0 (by decide +kernel)
  have hBpa' := r.bytesAt_kept hpre hm3 hwf (by omega) hBpa (by rw [hPA]; decide +kernel)
  have hP' := r.bytesAt_kept hpre hm3 hwf (by omega) hP (by rw [hpay]; decide +kernel)
  have h0 : Run.RegIs st3.data .X0 (r.off 3800) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .X1 (r.off 1616) := regIs_ptr hm3 rfl
  have h2 := x2_eq hm3 (c := 344) rfl (by decide)
  have hR3 := Regs.of_block hm3 rfl rfl hR
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS (a := 3800) (n := 344) (by unfold Scratch; omega)
    (by decide) hout
  have hP4 := r.bytesAt_of_call hpre hK3.1 (a := 3800) (n := 344) (by decide) (by decide) hout
    (o := 3768) (by omega) (by omega) hP'
  exact pc_at (a := r.pc b30Offset) (by rw [hpc4]; rfl)
    (seg_b30 hp hc hpre hx hE hpos hPA hpay hK4 (Regs.of_saved hS hR3)
      (copy_slice (c := 336) hc4 (by len_tac) hL32) (copy_slice (c := 0) hc4 (by len_tac) hB0')
      (copy_slice (c := 200) hc4 (by omega) hBpa') hP4 cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

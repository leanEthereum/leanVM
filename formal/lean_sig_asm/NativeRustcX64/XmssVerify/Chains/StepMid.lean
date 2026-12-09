module

public import NativeRustcX64.XmssVerify.Chains.StepTail

/-!
# A chain's step on x86-64, its middle: the value absorbed, the inlined `finalize`'s copies

From the clone at `360` (its state zero, `P | A` buffered at `560`, `buf_len` 40 at `696`) and the
payload, the value, at `2000`: `b29` to `b34` copy the value after `P | A` (`seg_b29`); `b35`,
`b31`, `b39` count the clone's `buf_len` to 58 and copy its zero state to the hasher at `704`
(`seg_b35`); `b40`, `b41` zero the block at `224` (`seg_b40`); `b42` copies the clone's 58
buffered bytes there (`seg_b42`); then `b43`.
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

variable [Host] {r : Run}

public section

/-- **`b42`**: the clone's 58 buffered bytes copied to the zeroed block; then `b43`. -/
theorem seg_b42 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h48 : r.WordAt m 48 (j + 1).toUInt64)
    (hbx : Run.RegIs m .rbx (BitVec.ofNat 64 58)) (h15 : Run.RegIs m .r15 (r.off 224))
    (h12 : Run.RegIs m .r12 (r.off 704))
    (h13 : Run.RegIs m .r13 (Labels.label "memcpy").toBitVec)
    (h14 : Run.RegIs m .r14 (Labels.label "memset").toBitVec)
    (hZ : BytesAt m.dmem (r.off 704) (List.replicate 200 0))
    (hK0 : BytesAt m.dmem (r.off 224) (List.replicate 136 0))
    (hB : BytesAt m.dmem (r.off 560) T) (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b42Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b43Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b43Offset).toBitVec)
    (k := [(.r15, .ptr 0 224), (.rbx, .lit 58), (.r13, .label "memcpy")])
    ⟨known_ptr h15, known_lit hbx, h13, trivial⟩
  refine blk r hp b42_in_code (List.cons_ne_nil _ _) run_b42 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm' hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm' hwf ho h hn
  have hZ' := kept (by len_tac) hZ (by decide +kernel)
  have hB' := kept (by omega) hB (by rw [hT]; decide +kernel)
  have hK0' := kept (by len_tac) hK0 (by decide +kernel)
  have h48' := kept (by simp [NativeRustc.length_wordBytes]) h48
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st.data .rdi (r.off 224) := regIs_ptr hm' rfl
  have h1 : Run.RegIs st.data .rsi (r.off 560) := regIs_ptr hm' rfl
  have h2 := toNat_of_lit hm' (y := .rdx) (c := 58) rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hK1.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hc2, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 224) (n := 58)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (hd : o + bs.length ≤ 224 ∨ 282 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 224) (n := 58) (by unfold Scratch; omega) (by decide) hout ho hd h
  have hT2 : BytesAt st2.data.dmem (r.off 224) T := copy_slice (c := 0) hc2 (by omega) hB'
  have hz : BytesAt st2.data.dmem (r.off 282) (List.replicate 78 0) := by
    have := BytesAt.slice hK0' 58 78
    rw [Run.off_add, List.drop_replicate, List.take_replicate] at this
    exact kept2 (by len_tac) (by len_tac) this
  exact pc_at (a := r.pc b43Offset) (by rw [hpc2]; rfl)
    (seg_b43 hp hc hpre hx hE hj hT hK2 (kept2 (by simp [NativeRustc.length_wordBytes])
        (by simp [NativeRustc.length_wordBytes]) h48')
      (RegIs.of_saved hS rfl (regIs_lit hm' (y := .rbx) rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h12))
      (RegIs.of_saved hS rfl (regIs_label (y := .r13) hm' rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h14))
      (kept2 (by len_tac) (by len_tac) hZ') (BytesAt.cat hT2 hz (by omega)) cont)

/-- **`b40`, `b41`**: the block at `224` zeroed (`memset` through the GOT); then `b42`. -/
theorem seg_b40 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h48 : r.WordAt m 48 (j + 1).toUInt64)
    (hbx : Run.RegIs m .rbx (BitVec.ofNat 64 58)) (h12 : Run.RegIs m .r12 (r.off 704))
    (h13 : Run.RegIs m .r13 (Labels.label "memcpy").toBitVec)
    (hZ : BytesAt m.dmem (r.off 704) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 560) T) (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b40Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b42Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b42Offset).toBitVec) (k := [(.rbx, .lit 58)])
    ⟨known_lit hbx, trivial⟩
  refine blk r hp b40_in_code (List.cons_ne_nil _ _) run_b40 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b41Offset) ((pc_false hpc).trans rfl) ?_
  refine blk r hp b41_in_code (List.cons_ne_nil _ _) (exec_after run_b40 run_b41) hwf
    (fun _ _ ↦ rfl) hm1 fun st2 hm2 hpc2 ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm2 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm2 hwf ho h hn
  have hZ' := kept (by len_tac) hZ (by decide +kernel)
  have hB' := kept (by omega) hB (by rw [hT]; decide +kernel)
  have h48' := kept (by simp [NativeRustc.length_wordBytes]) h48
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st2.data .rdi (r.off 224) := regIs_ptr hm2 rfl
  have h1 := toNat_of_lit hm2 (y := .rsi) (c := 0) rfl (by decide)
  have h2 := toNat_of_lit hm2 (y := .rdx) (c := 136) rfl (by decide)
  refine call_then hpc2 hc.2.1 (r.memset_pre hpre hK1.1 h0 h2 (by decide))
    fun st3 hpc3 hrsp3 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [h1] at hz
  have hK3 := Keep.of_call hpre hx hE hK1 hS hrsp3 (a := 224) (n := 136)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (hd : o + bs.length ≤ 224 ∨ 360 ≤ o) (h : BytesAt st2.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 224) (n := 136) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  exact pc_at (a := r.pc b42Offset) (by rw [hpc3]; rfl)
    (seg_b42 hp hc hpre hx hE hj hT hK3 (kept2 (by simp [NativeRustc.length_wordBytes])
        (by simp [NativeRustc.length_wordBytes]) h48')
      (RegIs.of_saved hS rfl (regIs_lit (y := .rbx) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r15) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm2 rfl h12))
      (RegIs.of_saved hS rfl (regIs_reg hm2 rfl h13))
      (RegIs.of_saved hS rfl (regIs_label (y := .r14) hm2 rfl))
      (kept2 (by len_tac) (by len_tac) hZ') hz (kept2 (by omega) (by omega) hB') cont)

/-- **`b35`, `b31`, `b39`**: the clone's `buf_len` 58, its zero state copied to the hasher at
`704`; then `b40`. -/
theorem seg_b35 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (h48 : r.WordAt m 48 (j + 1).toUInt64)
    (h12 : Run.RegIs m .r12 (BitVec.ofNat 64 18)) (h15 : Run.RegIs m .r15 (BitVec.ofNat 64 18))
    (h13 : Run.RegIs m .r13 (Labels.label "memcpy").toBitVec)
    (h696 : BytesAt m.dmem (r.off 696) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))))
    (hC0 : BytesAt m.dmem (r.off 360) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 560) T) (cont : StepCont r x E i j T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b35Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b40Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b40Offset).toBitVec)
    (k := [(.r12, .lit 18), (.r15, .lit 18), (.r13, .label "memcpy")])
    ⟨known_lit h12, known_lit h15, h13, trivial⟩) rfl h696
  refine blk r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b31Offset) ((pc_true hpc).trans (labelAt r hp b31_in_code rfl)) ?_
  refine blk r hp b31_in_code (List.cons_ne_nil _ _) (exec_after run_b35 run_b31) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b39Offset) ((pc_true hpc2).trans (labelAt r hp b39_in_code rfl)) ?_
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) (exec_after run_b31 run_b39) hwf
    (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hK3 := KeepC.of_block hpre hx hE hK hm3 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm3 hwf ho h hn
  have hC0' := kept (by len_tac) hC0 (by decide +kernel)
  have hB' := kept (by omega) hB (by rw [hT]; decide +kernel)
  have h48' := kept (by simp [NativeRustc.length_wordBytes]) h48
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st3.data .rdi (r.off 704) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .rsi (r.off 360) := regIs_ptr hm3 rfl
  have h2 := toNat_of_lit hm3 (y := .rdx) (c := 200) rfl (by decide)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hrsp4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS hrsp4 (a := 704) (n := 200)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (hd : o + bs.length ≤ 704 ∨ 904 ≤ o) (h : BytesAt st3.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK3.1 (a := 704) (n := 200) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  exact pc_at (a := r.pc b40Offset) (by rw [hpc4]; rfl)
    (seg_b40 hp hc hpre hx hE hj hT hK4 (kept2 (by simp [NativeRustc.length_wordBytes])
        (by simp [NativeRustc.length_wordBytes]) h48')
      (RegIs.of_saved hS rfl (regIs_lit (y := .rbx) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r12) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r13) hm3 rfl))
      (copy_slice (c := 0) hc4 (by len_tac) hC0') (kept2 (by omega) (by omega) hB') cont)

/-- **`b29` to `b34`**: the value copied into the clone's buffer after `P | A`; then `b35`. -/
theorem seg_b29 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {i j : Nat} (hj : j ≤ 2)
    {PA V : List UInt8} (hPA : PA.length = 40) (hV : V.length = 18) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (h48 : r.WordAt m 48 (j + 1).toUInt64)
    (h13 : Run.RegIs m .r13 (Labels.label "memcpy").toBitVec)
    (h696 : BytesAt m.dmem (r.off 696) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))))
    (hC0 : BytesAt m.dmem (r.off 360) (List.replicate 200 0))
    (hCpa : BytesAt m.dmem (r.off 560) PA) (hval : BytesAt m.dmem (r.off 2000) V)
    (cont : StepCont r x E i j (PA ++ V) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b29Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b35Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b35Offset).toBitVec)
    (k := [(.r13, .label "memcpy")]) ⟨h13, trivial⟩) rfl h696
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) run_b29 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b32Offset) (hpc.trans (labelAt r hp b32_in_code rfl)) ?_
  refine blk r hp b32_in_code (List.cons_ne_nil _ _) (exec_after run_b29 run_b32) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b33Offset) ((pc_false hpc2).trans rfl) ?_
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) (exec_after run_b32 run_b33) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b34Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) (exec_after run_b33 run_b34) hwf
    (fun _ _ ↦ rfl) hm3 fun st4 hm4 hpc4 ↦ ?_
  have hK4 := KeepC.of_block hpre hx hE hK hm4 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm4 hwf ho h hn
  have h696' := bytesAt_write_val hm4 (r := 0) (b := r.base) (sz := frameRegion) rfl (o := 696)
    (n := 8) (v := .lit 40) (by decide) (by decide +kernel)
  have hC0' := kept (by len_tac) hC0 (by decide +kernel)
  have hCpa' := kept (by omega) hCpa (by rw [hPA]; decide +kernel)
  have hval' := kept (by omega) hval (by rw [hV]; decide +kernel)
  have h48' := kept (by simp [NativeRustc.length_wordBytes]) h48
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st4.data .rdi (r.off 600) := regIs_ptr hm4 rfl
  have h1 : Run.RegIs st4.data .rsi (r.off 2000) := regIs_ptr hm4 rfl
  have h2 := toNat_of_lit hm4 (y := .rdx) (c := 18) rfl (by decide)
  refine call_then hpc4 hc.1 (r.memcpy_pre hpre hK4.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st5 hpc5 hrsp5 hpost ↦ ?_
  obtain ⟨hc5, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK5 := Keep.of_call hpre hx hE hK4 hS hrsp5 (a := 600) (n := 18)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5688)
      (hd : o + bs.length ≤ 600 ∨ 618 ≤ o) (h : BytesAt st4.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK4.1 (a := 600) (n := 18) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  have hV5 : BytesAt st5.data.dmem (r.off 600) V := copy_slice (c := 0) hc5 (by omega) hval'
  exact pc_at (a := r.pc b35Offset) (by rw [hpc5]; rfl)
    (seg_b35 hp hc hpre hx hE hj (by simp [hPA, hV]) hK5
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h48')
      (RegIs.of_saved hS rfl (regIs_lit (y := .r12) hm4 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .r15) hm4 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r13) hm4 rfl))
      (kept2 (by len_tac) (by len_tac) h696') (kept2 (by len_tac) (by len_tac) hC0')
      (BytesAt.cat (kept2 (by omega) (by omega) hCpa') hV5 (by omega)) cont)

end

end NativeRustcX64.XmssVerifyProof.Chains

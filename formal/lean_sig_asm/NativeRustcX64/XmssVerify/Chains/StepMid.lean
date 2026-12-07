module

public import NativeRustcX64.XmssVerify.Chains.StepTail

/-!
# A chain's step on x86-64, its middle: the clone, the payload, the inlined `finalize`'s copies

From hasher B (`280`) holding `P | ADRS` (32 bytes buffered at `480`, its state zero, `buf_len`
16 at `616` before the loop's last count) and the payload at `1304`: `b29`, `b25`, `b33` count
`buf_len` to 32 and clone B to `1336` (`seg_b29`); `b34` to `b39` copy the payload into the
clone's buffer (`1536`) after its 32 bytes (`seg_b34`); `b40`, `b36`, `b44` count the clone's
`buf_len` to 64 and copy its zero state back to B (`seg_b40`); `b45`, `b46` zero the block at
`144` (`seg_b45`); `b47` copies the clone's 64 buffered bytes there (`seg_b47`); then `b48`.
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

variable [Host] {r : Run}

public section

/-- **`b47`**: the clone's 64 buffered bytes copied to the zeroed block; then `b48`. -/
theorem seg_b47 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (h13 : Run.RegIs m .r13 (r.off 144))
    (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 64)) (h15 : Run.RegIs m .r15 (r.off 280))
    (hbx : Run.RegIs m .rbx (Labels.label "memset").toBitVec)
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hA0 : BytesAt m.dmem (r.off 280) (List.replicate 200 0))
    (hK0 : BytesAt m.dmem (r.off 144) (List.replicate 136 0))
    (hB : BytesAt m.dmem (r.off 1536) T) (cont : StepCont r x E i pos T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b47Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b48Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b48Offset).toBitVec)
    (k := [(.r13, .ptr 0 144), (.r14, .lit 64), (.r12, .label "memcpy")])
    ⟨known_ptr h13, known_lit h14, h12, trivial⟩
  refine blk r hp b47_in_code (List.cons_ne_nil _ _) run_b47 hwf (fun _ _ ↦ rfl) hm
    fun st hm' hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm' hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm' hwf ho h hn
  have hA0' := kept (by len_tac) hA0 (by decide +kernel)
  have hB' := kept (by omega) hB (by rw [hT]; decide +kernel)
  have hK0' := kept (by len_tac) hK0 (by decide +kernel)
  have h40' := kept (by simp [NativeRustc.length_wordBytes]) h40
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st.data .rdi (r.off 144) := regIs_ptr hm' rfl
  have h1 : Run.RegIs st.data .rsi (r.off 1536) := regIs_ptr hm' rfl
  have h2 := toNat_of_lit hm' (y := .rdx) (c := 64) rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hK1.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hc2, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 144) (n := 64)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 144 ∨ 208 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 144) (n := 64) (by unfold Scratch; omega) (by decide) hout ho hd h
  have hT2 : BytesAt st2.data.dmem (r.off 144) T := copy_slice (c := 0) hc2 (by omega) hB'
  have hz : BytesAt st2.data.dmem (r.off 208) (List.replicate 72 0) := by
    have := BytesAt.slice hK0' 64 72
    rw [Run.off_add, List.drop_replicate, List.take_replicate] at this
    exact kept2 (by len_tac) (by len_tac) this
  exact pc_at (a := r.pc b48Offset) (by rw [hpc2]; rfl)
    (seg_b48 hp hc hpre hx hE hpos hT hK2
      (RegIs.of_saved hS rfl (regIs_lit hm' (y := .r14) rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl h15))
      (RegIs.of_saved hS rfl (regIs_reg hm' rfl hbx))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm' rfl))
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40')
      (kept2 (by len_tac) (by len_tac) hA0') (BytesAt.cat hT2 hz (by omega)) cont)

/-- **`b45`, `b46`**: the block at `144` zeroed; then `b47`. -/
theorem seg_b45 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 64))
    (h15 : Run.RegIs m .r15 (r.off 280))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hA0 : BytesAt m.dmem (r.off 280) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 1536) T) (cont : StepCont r x E i pos T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b45Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b47Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b47Offset).toBitVec) (k := [(.r14, .lit 64)])
    ⟨known_lit h14, trivial⟩
  refine blk r hp b45_in_code (List.cons_ne_nil _ _) run_b45 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b46Offset) ((pc_false hpc).trans rfl) ?_
  refine blk r hp b46_in_code (List.cons_ne_nil _ _) (exec_after run_b45 run_b46) hwf
    (fun _ _ ↦ rfl) hm1 fun st2 hm2 hpc2 ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm2 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm2 hwf ho h hn
  have hA0' := kept (by len_tac) hA0 (by decide +kernel)
  have hB' := kept (by omega) hB (by rw [hT]; decide +kernel)
  have h40' := kept (by simp [NativeRustc.length_wordBytes]) h40
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st2.data .rdi (r.off 144) := regIs_ptr hm2 rfl
  have h1 := toNat_of_lit hm2 (y := .rsi) (c := 0) rfl (by decide)
  have h2 := toNat_of_lit hm2 (y := .rdx) (c := 136) rfl (by decide)
  refine call_then hpc2 hc.2.1 (r.memset_pre hpre hK1.1 h0 h2 (by decide))
    fun st3 hpc3 hrsp3 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [h1] at hz
  have hK3 := Keep.of_call hpre hx hE hK1 hS hrsp3 (a := 144) (n := 136)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 144 ∨ 280 ≤ o) (h : BytesAt st2.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 144) (n := 136) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  exact pc_at (a := r.pc b47Offset) (by rw [hpc3]; rfl)
    (seg_b47 hp hc hpre hx hE hpos hT hK3 (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .r14) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm2 rfl h15))
      (RegIs.of_saved hS rfl (regIs_label (y := .rbx) hm2 rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm2 rfl h12))
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40')
      (kept2 (by len_tac) (by len_tac) hA0') hz (kept2 (by omega) (by omega) hB') cont)

/-- **`b40`, `b36`, `b44`**: the clone's `buf_len` 64, its zero state copied back to hasher B;
then `b45`. -/
theorem seg_b40 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 64) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (hbx : Run.RegIs m .rbx (BitVec.ofNat 64 32))
    (h15 : Run.RegIs m .r15 (BitVec.ofNat 64 32))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hC32 : BytesAt m.dmem (r.off 1672) ((List.range 8).map (byteOf (BitVec.ofNat 64 32))))
    (hC0 : BytesAt m.dmem (r.off 1336) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 1536) T) (cont : StepCont r x E i pos T R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b40Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b45Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b45Offset).toBitVec)
    (k := [(.rbx, .lit 32), (.r15, .lit 32), (.r12, .label "memcpy")])
    ⟨known_lit hbx, known_lit h15, h12, trivial⟩) rfl hC32
  refine blk r hp b40_in_code (List.cons_ne_nil _ _) run_b40 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b36Offset) ((pc_true hpc).trans (labelAt r hp b36_in_code rfl)) ?_
  refine blk r hp b36_in_code (List.cons_ne_nil _ _) (exec_after run_b40 run_b36) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b44Offset) ((pc_true hpc2).trans (labelAt r hp b44_in_code rfl)) ?_
  refine blk r hp b44_in_code (List.cons_ne_nil _ _) (exec_after run_b36 run_b44) hwf
    (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hK3 := KeepC.of_block hpre hx hE hK hm3 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm3 hwf ho h hn
  have hC0' := kept (by len_tac) hC0 (by decide +kernel)
  have hB' := kept (by omega) hB (by rw [hT]; decide +kernel)
  have h40' := kept (by simp [NativeRustc.length_wordBytes]) h40
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st3.data .rdi (r.off 280) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .rsi (r.off 1336) := regIs_ptr hm3 rfl
  have h2 := toNat_of_lit hm3 (y := .rdx) (c := 200) rfl (by decide)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hrsp4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS hrsp4 (a := 280) (n := 200)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 280 ∨ 480 ≤ o) (h : BytesAt st3.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK3.1 (a := 280) (n := 200) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  exact pc_at (a := r.pc b45Offset) (by rw [hpc4]; rfl)
    (seg_b45 hp hc hpre hx hE hpos hT hK4 (RegIs.of_saved hS rfl (regIs_lit (y := .r14) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r15) hm3 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm3 rfl))
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40')
      (copy_slice (c := 0) hc4 (by len_tac) hC0') (kept2 (by omega) (by omega) hB') cont)

/-- **`b34` to `b39`**: the payload copied into the clone's buffer after its 32 bytes; then
`b40`. -/
theorem seg_b34 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {SA pl : List UInt8} (hSA : SA.length = 32) (hpl : pl.length = 32)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E i m)
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hC32 : BytesAt m.dmem (r.off 1672) ((List.range 8).map (byteOf (BitVec.ofNat 64 32))))
    (hC0 : BytesAt m.dmem (r.off 1336) (List.replicate 200 0))
    (hCsa : BytesAt m.dmem (r.off 1536) SA) (hP : BytesAt m.dmem (r.off 1304) pl)
    (cont : StepCont r x E i pos (SA ++ pl) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b34Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b40Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b40Offset).toBitVec)
    (k := [(.r12, .label "memcpy")]) ⟨h12, trivial⟩) rfl hC32
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) run_b34 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b37Offset) (hpc.trans (labelAt r hp b37_in_code rfl)) ?_
  refine blk r hp b37_in_code (List.cons_ne_nil _ _) (exec_after run_b34 run_b37) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b38Offset) ((pc_false hpc2).trans rfl) ?_
  refine blk r hp b38_in_code (List.cons_ne_nil _ _) (exec_after run_b37 run_b38) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b39Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b39_in_code (List.cons_ne_nil _ _) (exec_after run_b38 run_b39) hwf
    (fun _ _ ↦ rfl) hm3 fun st4 hm4 hpc4 ↦ ?_
  have hK4 := KeepC.of_block hpre hx hE hK hm4 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm4 hwf ho h hn
  have hC32' := bytesAt_write_val hm4 (r := 0) (b := r.base) (sz := frameRegion) rfl (o := 1672)
    (n := 8) (v := .lit 32) (by decide) (by decide +kernel)
  have hC0' := kept (by len_tac) hC0 (by decide +kernel)
  have hCsa' := kept (by omega) hCsa (by rw [hSA]; decide +kernel)
  have hP' := kept (by omega) hP (by rw [hpl]; decide +kernel)
  have h40' := kept (by simp [NativeRustc.length_wordBytes]) h40
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st4.data .rdi (r.off 1568) := regIs_ptr hm4 rfl
  have h1 : Run.RegIs st4.data .rsi (r.off 1304) := regIs_ptr hm4 rfl
  have h2 := toNat_of_lit hm4 (y := .rdx) (c := 32) rfl (by decide)
  refine call_then hpc4 hc.1 (r.memcpy_pre hpre hK4.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st5 hpc5 hrsp5 hpost ↦ ?_
  obtain ⟨hc5, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK5 := Keep.of_call hpre hx hE hK4 hS hrsp5 (a := 1568) (n := 32)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 1568 ∨ 1600 ≤ o) (h : BytesAt st4.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK4.1 (a := 1568) (n := 32) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  have hP5 : BytesAt st5.data.dmem (r.off 1568) pl := copy_slice (c := 0) hc5 (by omega) hP'
  exact pc_at (a := r.pc b40Offset) (by rw [hpc5]; rfl)
    (seg_b40 hp hc hpre hx hE hpos (by simp; omega) hK5
      (RegIs.of_saved hS rfl (regIs_lit (y := .rbx) hm4 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .r15) hm4 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm4 rfl))
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40')
      (kept2 (by len_tac) (by len_tac) hC32') (kept2 (by len_tac) (by len_tac) hC0')
      (BytesAt.cat (kept2 (by omega) (by omega) hCsa') hP5 (by omega)) cont)

/-- **`b29`, `b25`, `b33`**: hasher B's `buf_len` 32, B cloned to `1336`; then `b34`. -/
theorem seg_b29 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {SA pl : List UInt8} (hSA : SA.length = 32) (hpl : pl.length = 32)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E i m)
    (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 16)) (hbx : Run.RegIs m .rbx (BitVec.ofNat 64 16))
    (h13 : Run.RegIs m .r13 (r.off 144)) (h15 : Run.RegIs m .r15 (r.off 280))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h40 : r.WordAt m 40 (pos + 1).toUInt64)
    (hB16 : BytesAt m.dmem (r.off 616) ((List.range 8).map (byteOf (BitVec.ofNat 64 16))))
    (hB0 : BytesAt m.dmem (r.off 280) (List.replicate 200 0))
    (hBsa : BytesAt m.dmem (r.off 480) SA) (hP : BytesAt m.dmem (r.off 1304) pl)
    (cont : StepCont r x E i pos (SA ++ pl) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b29Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b34Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b34Offset).toBitVec)
    (k := [(.r14, .lit 16), (.rbx, .lit 16), (.r13, .ptr 0 144), (.r15, .ptr 0 280),
      (.r12, .label "memcpy")])
    ⟨known_lit h14, known_lit hbx, known_ptr h13, known_ptr h15, h12, trivial⟩) rfl hB16
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) run_b29 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b25Offset) ((pc_true hpc).trans (labelAt r hp b25_in_code rfl)) ?_
  refine blk r hp b25_in_code (List.cons_ne_nil _ _) (exec_after run_b29 run_b25) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b33Offset) ((pc_true hpc2).trans (labelAt r hp b33_in_code rfl)) ?_
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) (exec_after run_b25 run_b33) hwf
    (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hK3 := KeepC.of_block hpre hx hE hK hm3 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm3 hwf ho h hn
  have hB32 := bytesAt_write_val hm3 (r := 0) (b := r.base) (sz := frameRegion) rfl (o := 616)
    (n := 8) (v := .lit 32) (by decide) (by decide +kernel)
  have hB0' := kept (by len_tac) hB0 (by decide +kernel)
  have hBsa' := kept (by omega) hBsa (by rw [hSA]; decide +kernel)
  have hP' := kept (by omega) hP (by rw [hpl]; decide +kernel)
  have h40' := kept (by simp [NativeRustc.length_wordBytes]) h40
    (by rw [NativeRustc.length_wordBytes]; decide +kernel)
  have h0 : Run.RegIs st3.data .rdi (r.off 1336) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .rsi (r.off 280) := regIs_ptr hm3 rfl
  have h2 := toNat_of_lit hm3 (y := .rdx) (c := 344) rfl (by decide)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hK3.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hrsp4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS hrsp4 (a := 1336) (n := 344)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 1336 ∨ 1680 ≤ o) (h : BytesAt st3.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK3.1 (a := 1336) (n := 344) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  exact pc_at (a := r.pc b34Offset) (by rw [hpc4]; rfl)
    (seg_b34 hp hc hpre hx hE hpos hSA hpl hK4
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm3 rfl))
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40')
      (copy_slice (c := 336) hc4 (by len_tac) hB32) (copy_slice (c := 0) hc4 (by len_tac) hB0')
      (copy_slice (c := 200) hc4 (by omega) hBsa') (kept2 (by omega) (by omega) hP') cont)

end

end NativeRustcX64.XmssVerifyProof.Chains

module

public import NativeRustcX64.XmssVerify.Chains.StepMid

/-!
# A chain's step on x86-64, its head: the payload, the address, `P`, the address and the value
absorbed

`b14` copies the chain's value to `1104`, builds the step's address `adrs 0 e i j` at `282` and
`memset`s the hasher at `1136` (`seg_b14`); `b15` to `b23` write `P` into its buffer (`1336`), count
`buf_len` to 20, spill the next position at `56` and copy the address after `P` (`seg_b15`);
`b24`, `b20`, `b28`, `b30` to `b32` count `buf_len` to 42 and copy the value after `P | A`
(`seg_b24`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

public section

/-- A chain step's address, as `b14` writes it: a zero, eight zeros, the type zero, the three
words. -/
theorem adrs_chain (e a b : UInt32) :
    adrs 0 e a b = List.replicate 1 0 ++ (List.replicate 8 0 ++ (List.replicate 1 0 ++
      (be32 e ++ (be32 a ++ be32 b)))) := by
  simp only [adrs, List.append_assoc]
  rfl

variable [Host] {r : Run}

/-- **`b24`, `b20`, `b28`, `b30` to `b32`**: the hasher's `buf_len` 40, the value copied into its
buffer after `P | A`; then `b33`. -/
theorem seg_b24 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {PA V : List UInt8} (hPA : PA.length = 42) (hV : V.length = 20) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (h56 : r.WordAt m 56 (j + 1).toUInt64)
    (hbp : Run.RegIs m .rbp (BitVec.ofNat 64 22)) (h15 : Run.RegIs m .r15 (BitVec.ofNat 64 22))
    (h13 : Run.RegIs m .r13 (r.off 1336))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (h1472 : BytesAt m.dmem (r.off 1472) ((List.range 8).map (byteOf (BitVec.ofNat 64 20))))
    (hZ : BytesAt m.dmem (r.off 1136) (List.replicate 200 0))
    (hBpa : BytesAt m.dmem (r.off 1336) PA) (hval : BytesAt m.dmem (r.off 1104) V)
    (cont : StepCont r x E i j (PA ++ V) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b24Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b33Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b33Offset).toBitVec)
    (k := [(.rbp, .lit 22), (.r15, .lit 22), (.r13, .ptr 0 1336), (.r12, .label "memcpy")])
    ⟨known_lit hbp, known_lit h15, known_ptr h13, h12, trivial⟩) rfl h1472
  refine blk r hp b24_in_code (List.cons_ne_nil _ _) run_b24 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b20Offset) ((pc_true hpc).trans (labelAt r hp b20_in_code rfl)) ?_
  refine blk r hp b20_in_code (List.cons_ne_nil _ _) (exec_after run_b24 run_b20) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b28Offset) ((pc_true hpc2).trans (labelAt r hp b28_in_code rfl)) ?_
  refine blk r hp b28_in_code (List.cons_ne_nil _ _) (exec_after run_b20 run_b28) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b30Offset) (hpc3.trans (labelAt r hp b30_in_code rfl)) ?_
  refine blk r hp b30_in_code (List.cons_ne_nil _ _) (exec_after run_b28 run_b30) hwf
    (fun _ h ↦ nomatch h) hm3 fun st4 hm4 hpc4 ↦ ?_
  refine pc_at (a := r.pc b31Offset) ((pc_false hpc4).trans rfl) ?_
  refine blk r hp b31_in_code (List.cons_ne_nil _ _) (exec_after run_b30 run_b31) hwf
    (fun _ h ↦ nomatch h) hm4 fun st5 hm5 hpc5 ↦ ?_
  refine pc_at (a := r.pc b32Offset) ((pc_false hpc5).trans rfl) ?_
  refine blk r hp b32_in_code (List.cons_ne_nil _ _) (exec_after run_b31 run_b32) hwf
    (fun _ _ ↦ rfl) hm5 fun st6 hm6 hpc6 ↦ ?_
  have hK6 := KeepC.of_block hpre hx hE hK hm6 hwf (by native_decide) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm6 hwf ho h hn
  have h42 := bytesAt_write_val hm6 (r := 0) (b := r.base) (sz := frameRegion) rfl (o := 1472)
    (n := 8) (v := .lit 42) (by native_decide) (by native_decide)
  have hZ' := kept (by len_tac) hZ (by native_decide)
  have hBpa' := kept (by omega) hBpa (by rw [hPA]; native_decide)
  have hval' := kept (by omega) hval (by rw [hV]; native_decide)
  have h56' := kept (by simp [NativeRustc.length_wordBytes]) h56
    (by rw [NativeRustc.length_wordBytes]; native_decide)
  have h0 : Run.RegIs st6.data .rdi (r.off 1378) := regIs_ptr hm6 rfl
  have h1 : Run.RegIs st6.data .rsi (r.off 1104) := regIs_ptr hm6 rfl
  have h2 := toNat_of_lit hm6 (y := .rdx) (c := 20) rfl (by native_decide)
  refine call_then hpc6 hc.memcpy (r.memcpy_pre hpre hK6.1 h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st7 hpc7 hrsp7 hpost ↦ ?_
  obtain ⟨hc7, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK7 := Keep.of_call hpre hx hE hK6 hS hrsp7 (a := 1378) (n := 20)
    (by unfold Scratch; omega) (by native_decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (hd : o + bs.length ≤ 1378 ∨ 1398 ≤ o) (h : BytesAt st6.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK6.1 (a := 1378) (n := 20) (by unfold Scratch; omega) (by native_decide) hout
      ho hd h
  have hV7 : BytesAt st7.data.dmem (r.off 1378) V := copy_slice (c := 0) hc7 (by omega) hval'
  exact pc_at (a := r.pc b33Offset) (by rw [hpc7]; rfl)
    (seg_b33 hp hc hpre hx hE hj (by simp [hPA, hV]) hK7
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes])
        h56')
      (RegIs.of_saved hS rfl (regIs_lit (y := .rbp) hm6 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .r15) hm6 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm6 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm6 rfl))
      (kept2 (by len_tac) (by len_tac) h42) (kept2 (by len_tac) (by len_tac) hZ')
      (BytesAt.cat (kept2 (by omega) (by omega) hBpa') hV7 (by omega)) cont)

/-- **`b15` to `b23`**: `P` written into the hasher's buffer, `buf_len` 20, the next position
spilled at `56`, the address copied after `P`; then `b24`. -/
theorem seg_b15 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {A V : List UInt8} (hA : A.length = 22) (hV : V.length = 20) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (hbx : Run.RegIs m .rbx (BitVec.ofNat 64 j))
    (h15 : Run.RegIs m .r15 (r.off 180)) (h13 : Run.RegIs m .r13 (r.off 1336))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (hZ : BytesAt m.dmem (r.off 1136) (List.replicate 344 0))
    (hadr : BytesAt m.dmem (r.off 282) A) (hval : BytesAt m.dmem (r.off 1104) V)
    (cont : StepCont r x E i j (r.pp ++ A ++ V) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b15Offset⟩ := by
  have h1472 : BytesAt m.dmem (r.off 1472) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
    rw [bytes_zero]
    have := BytesAt.slice hZ 336 8
    rwa [Run.off_add, List.drop_replicate, List.take_replicate] at this
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b24Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b24Offset).toBitVec)
    (k := [(.r15, .ptr 0 180), (.r13, .ptr 0 1336), (.r12, .label "memcpy")])
    ⟨known_ptr h15, known_ptr h13, h12, trivial⟩) rfl h1472
  refine blk r hp b15_in_code (List.cons_ne_nil _ _) run_b15 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b18Offset) ((pc_true hpc).trans (labelAt r hp b18_in_code rfl)) ?_
  refine blk r hp b18_in_code (List.cons_ne_nil _ _) (exec_after run_b15 run_b18) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b21Offset) (hpc2.trans (labelAt r hp b21_in_code rfl)) ?_
  refine blk r hp b21_in_code (List.cons_ne_nil _ _) (exec_after run_b18 run_b21) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b22Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b22_in_code (List.cons_ne_nil _ _) (exec_after run_b21 run_b22) hwf
    (fun _ h ↦ nomatch h) hm3 fun st4 hm4 hpc4 ↦ ?_
  refine pc_at (a := r.pc b23Offset) ((pc_false hpc4).trans rfl) ?_
  refine blk r hp b23_in_code (List.cons_ne_nil _ _) (exec_after run_b22 run_b23) hwf
    (fun _ _ ↦ rfl) hm4 fun st5 hm5 hpc5 ↦ ?_
  have hK5 := KeepC.of_block hpre hx hE hK hm5 hwf (by native_decide) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm5 hwf ho h hn
  have hpp := frame_copiesLoads hm5 (o := 1336) (o' := 180) (n := 20) (by native_decide)
    (by native_decide) (length_pp r) (pp_at hK.2.1.1)
  have h20 := bytesAt_write_val hm5 (r := 0) (b := r.base) (sz := frameRegion) rfl (o := 1472)
    (n := 8) (v := .lit 20) (by native_decide) (by native_decide)
  have h56 := frame_write_word hm5 (o := 56) (v := .bin .add .W64 (.reg .rbx) (.lit 1))
    (w := (j + 1).toUInt64) (by native_decide) (by native_decide) (by
      have hl : (r.env m (fun _ ↦ 0) (r.pc b24Offset).toBitVec).regs .rbx =
          BitVec.ofNat 64 j := hbx
      sym_simp
      rw [hl, toBitVec_toUInt64, BitVec.ofNat_add])
  have hZ200 : BytesAt m.dmem (r.off 1136) (List.replicate 200 0) := by
    have := take_of_bytesAt hZ 200
    rwa [List.take_replicate, show min 200 344 = 200 from rfl] at this
  have hZ' := kept (by len_tac) hZ200 (by native_decide)
  have hadr' := kept (by omega) hadr (by rw [hA]; native_decide)
  have hval' := kept (by omega) hval (by rw [hV]; native_decide)
  have h0 : Run.RegIs st5.data .rdi (r.off 1356) := regIs_ptr hm5 rfl
  have h1 : Run.RegIs st5.data .rsi (r.off 282) := regIs_ptr hm5 rfl
  have h2 := toNat_of_lit hm5 (y := .rdx) (c := 22) rfl (by native_decide)
  refine call_then hpc5 hc.memcpy (r.memcpy_pre hpre hK5.1 h0 h1 h2 (by native_decide) (by native_decide)
    (by native_decide)) fun st6 hpc6 hrsp6 hpost ↦ ?_
  obtain ⟨hc6, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK6 := Keep.of_call hpre hx hE hK5 hS hrsp6 (a := 1356) (n := 22)
    (by unfold Scratch; omega) (by native_decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (hd : o + bs.length ≤ 1356 ∨ 1378 ≤ o) (h : BytesAt st5.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK5.1 (a := 1356) (n := 22) (by unfold Scratch; omega) (by native_decide) hout
      ho hd h
  have hA6 : BytesAt st6.data.dmem (r.off 1356) A := copy_slice (c := 0) hc6 (by omega) hadr'
  exact pc_at (a := r.pc b24Offset) (by rw [hpc6]; rfl)
    (seg_b24 hp hc hpre hx hE hj (PA := r.pp ++ A) (by simp [length_pp, hA]) hV hK6
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes])
        h56)
      (RegIs.of_saved hS rfl (regIs_lit (y := .rbp) hm5 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .r15) hm5 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm5 rfl))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm5 rfl))
      (kept2 (by len_tac) (by len_tac) h20) (kept2 (by len_tac) (by len_tac) hZ')
      (BytesAt.cat (kept2 (by rw [length_pp]; omega) (by rw [length_pp]; omega) hpp) hA6
        (by rw [length_pp]))
      (kept2 (by omega) (by omega) hval') cont)

/-- **`b14`**: the value `v` copied to `1104`, step `j`'s address `adrs 0 e i j` at `282`,
`memset` of the hasher; then `b15`. -/
theorem seg_b14 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 80) (hE : E.length ≤ 1600) {i j : Nat} (hj : j ≤ 2)
    {v : List UInt8} (hv : v.length = 20) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E i m) (hR : Regs r m j) (hval : BytesAt m.dmem (r.off 240) v)
    (cont : StepCont r x E i j (r.pp ++ adrs 0 r.e i.toUInt32 j.toUInt32 ++ v) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b14Offset⟩ := by
  obtain ⟨hbx, hbp, h12, h13, h15⟩ := hR
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b15Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b15Offset).toBitVec)
    (k := [(.rbp, .label "memset")]) ⟨hbp, trivial⟩
  refine blk r hp b14_in_code (List.cons_ne_nil _ _) run_b14 hwf (fun _ _ ↦ rfl) hm
    fun st hm1 hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm1 hwf (by native_decide) rfl
  -- the payload: the value
  have hpl := frame_copiesLoads hm1 (o := 1104) (o' := 240) (n := 20) (by native_decide)
    (by native_decide) hv hval
  -- the address
  have p1 := frame_write_val hm1 (o := 282) (n := 1) (v := .lit 0) (by native_decide) (by native_decide)
  have p2 := frame_write_val hm1 (o := 283) (n := 8) (v := .lit 0) (by native_decide) (by native_decide)
  have p3 := frame_write_val hm1 (o := 291) (n := 1) (v := .lit 0) (by native_decide) (by native_decide)
  have p4 := frame_copiesLoads hm1 (o := 292) (o' := 12) (n := 4) (by native_decide) (by native_decide)
    (length_be32 r.e) hK.2.1.2.1
  have p5 := frame_copiesLoads hm1 (o := 296) (o' := 152) (n := 4) (by native_decide) (by native_decide)
    (length_be32 _) hK.2.2.2
  have p6 := frame_write_val hm1 (o := 300) (n := 4)
    (v := .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.reg .rbx)))) (by native_decide)
    (by native_decide)
  have e0 : (Sym.lit 0).eval (r.env m (fun _ ↦ 0) (r.pc b15Offset).toBitVec) =
      BitVec.ofNat 64 0 := rfl
  rw [e0, bytes_zero] at p1 p2 p3
  have ht : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 j)).toNat = j := by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show Width.W32.bits = 32 from rfl]
    omega
  have e6 : (List.range 4).map (byteOf ((Sym.un .trunc .W32 (.un .bswap .W32
      (.un .trunc .W32 (.reg .rbx)))).eval (r.env m (fun _ ↦ 0) (r.pc b15Offset).toBitVec))) =
      be32 j.toUInt32 := by
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (UnOp.apply .trunc .W32 (m.regs.get64 .rbx))))) = _
    rw [show m.regs.get64 .rbx = BitVec.ofNat 64 j from hbx, bytes_bswap32 (by omega), ht]
  rw [e6] at p6
  have hadr : BytesAt st.data.dmem (r.off 282) (adrs 0 r.e i.toUInt32 j.toUInt32) := by
    rw [adrs_chain]
    exact BytesAt.cat p1 (BytesAt.cat p2 (BytesAt.cat p3 (BytesAt.cat p4 (BytesAt.cat p5 p6
      rfl) rfl) rfl) rfl) rfl
  have h0 : Run.RegIs st.data .rdi (r.off 1136) := regIs_ptr hm1 rfl
  have h1 := toNat_of_lit hm1 (y := .rsi) (c := 0) rfl (by native_decide)
  have h2 := toNat_of_lit hm1 (y := .rdx) (c := 344) rfl (by native_decide)
  refine call_then hpc hc.memset (r.memset_pre hpre hK1.1 h0 h2 (by native_decide))
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [h1] at hz
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 1136) (n := 344)
    (by unfold Scratch; omega) (by native_decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 6648)
      (hd : o + bs.length ≤ 1136 ∨ 1480 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 1136) (n := 344) (by unfold Scratch; omega) (by native_decide) hout
      ho hd h
  have hlenA := length_adrs 0 r.e i.toUInt32 j.toUInt32
  exact pc_at (a := r.pc b15Offset) (by rw [hpc2]; rfl)
    (seg_b15 hp hc hpre hx hE hj hlenA hv hK2
      (RegIs.of_saved hS rfl (regIs_reg hm1 rfl hbx))
      (RegIs.of_saved hS rfl (regIs_reg hm1 rfl h15))
      (RegIs.of_saved hS rfl (regIs_reg hm1 rfl h13))
      (RegIs.of_saved hS rfl (regIs_reg hm1 rfl h12)) hz
      (kept2 (by rw [hlenA]; native_decide) (by rw [hlenA]; native_decide) hadr)
      (kept2 (by rw [hv]; native_decide) (by rw [hv]; native_decide) hpl) cont)

end

end NativeRustcX64.XmssVerifyProof.Chains

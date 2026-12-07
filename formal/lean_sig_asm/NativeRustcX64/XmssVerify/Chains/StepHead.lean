module

public import NativeRustcX64.XmssVerify.Chains.StepMid

/-!
# A chain's step on x86-64, its head: the address, the payload, `P` and the address absorbed

`b19` builds the step's address at `144` and its payload (the value and the chain index) at
`1304`, then `memset`s hasher B (`seg_b19`); `b20` to `b28` write `P` into B's buffer, count
`buf_len` to 16, spill the next position at `40` and copy the address after `P` (`seg_b20`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The address's byte `t | pos << 5` as `b19` computes it from R14 (`shlb $5`, `incb`). -/
def stepByteSym : Sym :=
  .un .trunc .W8 (.bin .merge .W8
    (.bin .merge .W8 (.un .trunc .W32 (.reg .r14)) (.bin .shl .W8 (.un .trunc .W32 (.reg .r14)) (.lit 5)))
    (.bin .add .W8
      (.bin .merge .W8 (.un .trunc .W32 (.reg .r14)) (.bin .shl .W8 (.un .trunc .W32 (.reg .r14)) (.lit 5)))
      (.lit 1)))

end

public section

/-- `P`, the public key's last 16 bytes. -/
theorem length_pp (r : Run) : r.pp.length = 16 := by
  show (r.pkB.drop 16).length = 16
  simp [r.hpk]

theorem pp_at {r : Run} {m : MachineData} (h : r.Inputs m) : BytesAt m.dmem (r.off 96) r.pp := by
  have := BytesAt.slice h.1 16 16
  rwa [Run.off_add, List.take_of_length_le (by simp [r.hpk])] at this

/-- The bytes of a zero. -/
theorem bytes_zero (n : Nat) : (List.range n).map (byteOf (BitVec.ofNat 64 0)) = List.replicate n 0 := by
  apply List.ext_getElem (by simp)
  intro t _ _
  simp [byteOf]

/-- The low 4 bytes of a `u32` in a register. -/
theorem bytes_trunc32 (e : UInt32) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (BitVec.ofNat 64 e.toNat))) = u32Bytes e := by
  have h : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 e.toNat)).toNat = e.toNat := by
    have := e.toNat_lt
    show (((BitVec.ofNat 64 e.toNat).setWidth 32).setWidth 64).toNat = e.toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply List.ext_getElem (by simp [u32Bytes, leBytes])
  intro t _ _
  simp [byteOf, h, u32Bytes, leBytes, Nat.pow_mul]

/-- The address's step byte. -/
theorem bytes_stepByte [Labels] {env : Env} {pos : Nat} (hpos : pos ≤ 2)
    (h : env.regs .r14 = BitVec.ofNat 64 pos) :
    (List.range 1).map (byteOf (stepByteSym.eval env)) = [(1 : UInt8) ||| pos.toUInt8 <<< 5] := by
  simp only [stepByteSym, Sym.eval, h]
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals decide

/-- Step `pos`'s address of chain steps for the leaf index `e`. -/
theorem address_step (e : UInt32) (pos : Nat) :
    address ((tweak 1 0 e).withStep pos) =
      u32Bytes e ++ (([0, 0] : List UInt8) ++ (([0] : List UInt8) ++
        ([(1 : UInt8) ||| pos.toUInt8 <<< 5] ++ List.replicate 8 0))) := by
  simp only [address, tweak, Tweak.withStep, List.append_assoc]
  rfl

variable [Host] {r : Run}

/-- **`b20` to `b28`**: `P` written into hasher B's buffer, `buf_len` 16, the next position
spilled at `40`, the address copied after `P`; then `b29`. -/
theorem seg_b20 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {adr pl : List UInt8} (hadr : adr.length = 16) (hpl : pl.length = 32)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E i m)
    (h14 : Run.RegIs m .r14 (BitVec.ofNat 64 pos)) (h15 : Run.RegIs m .r15 (r.off 280))
    (hbp : Run.RegIs m .rbp (r.off 96))
    (h12 : Run.RegIs m .r12 (Labels.label "memcpy").toBitVec)
    (hB616 : BytesAt m.dmem (r.off 616) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))))
    (hB0 : BytesAt m.dmem (r.off 280) (List.replicate 200 0))
    (hA : BytesAt m.dmem (r.off 144) adr) (hP : BytesAt m.dmem (r.off 1304) pl)
    (cont : StepCont r x E i pos (r.pp ++ adr ++ pl) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b20Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b29Offset).toBitVec
  have hm := match_withLit (match_frameS hpre hK.1 (ret := (r.pc b29Offset).toBitVec)
    (k := [(.rbp, .ptr 0 96), (.r12, .label "memcpy")]) ⟨known_ptr hbp, h12, trivial⟩) rfl hB616
  refine blk r hp b20_in_code (List.cons_ne_nil _ _) run_b20 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b23Offset) ((pc_true hpc).trans (labelAt r hp b23_in_code rfl)) ?_
  refine blk r hp b23_in_code (List.cons_ne_nil _ _) (exec_after run_b20 run_b23) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b26Offset) (hpc2.trans (labelAt r hp b26_in_code rfl)) ?_
  refine blk r hp b26_in_code (List.cons_ne_nil _ _) (exec_after run_b23 run_b26) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b27Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b27_in_code (List.cons_ne_nil _ _) (exec_after run_b26 run_b27) hwf
    (fun _ h ↦ nomatch h) hm3 fun st4 hm4 hpc4 ↦ ?_
  refine pc_at (a := r.pc b28Offset) ((pc_false hpc4).trans rfl) ?_
  refine blk r hp b28_in_code (List.cons_ne_nil _ _) (exec_after run_b27 run_b28) hwf
    (fun _ _ ↦ rfl) hm4 fun st5 hm5 hpc5 ↦ ?_
  have hK5 := KeepC.of_block hpre hx hE hK hm5 hwf (by decide +kernel) rfl
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (h : BytesAt m.dmem (r.off o) bs) (hn : Run.noWriteIn _ o bs.length = true) ↦
    r.bytesAt_kept hpre hm5 hwf ho h hn
  have hpp := frame_copy16 hm5 (o := 480) (o' := 96) (by decide) (by decide +kernel)
    (by decide +kernel) (bs := r.pp) (length_pp r) (pp_at hK.2.1.1)
  have hB16 := bytesAt_write_val hm5 (r := 0) (b := r.base) (sz := frameRegion) rfl (o := 616)
    (n := 8) (v := .lit 16) (by decide) (by decide +kernel)
  have h40 := frame_write_word hm5 (o := 40) (v := .bin .add .W64 (.reg .r14) (.lit 1))
    (w := (pos + 1).toUInt64) (by decide) (by decide +kernel) (by
      have hl : (r.env m (fun _ ↦ 0) (r.pc b29Offset).toBitVec).regs .r14 = BitVec.ofNat 64 pos :=
        h14
      sym_simp
      rw [hl, toBitVec_toUInt64, BitVec.ofNat_add])
  have hB0' := kept (by len_tac) hB0 (by decide +kernel)
  have hA' := kept (by omega) hA (by rw [hadr]; decide +kernel)
  have hP' := kept (by omega) hP (by rw [hpl]; decide +kernel)
  have h0 : Run.RegIs st5.data .rdi (r.off 496) := regIs_ptr hm5 rfl
  have h1 : Run.RegIs st5.data .rsi (r.off 144) := regIs_ptr hm5 rfl
  have h2 := toNat_of_lit hm5 (y := .rdx) (c := 16) rfl (by decide)
  refine call_then hpc5 hc.1 (r.memcpy_pre hpre hK5.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st6 hpc6 hrsp6 hpost ↦ ?_
  obtain ⟨hc6, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK6 := Keep.of_call hpre hx hE hK5 hS hrsp6 (a := 496) (n := 16)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 496 ∨ 512 ≤ o) (h : BytesAt st5.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK5.1 (a := 496) (n := 16) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  have hA6 : BytesAt st6.data.dmem (r.off 496) adr := copy_slice (c := 0) hc6 (by omega) hA'
  exact pc_at (a := r.pc b29Offset) (by rw [hpc6]; rfl)
    (seg_b29 hp hc hpre hx hE hpos (SA := r.pp ++ adr) (by simp [length_pp, hadr]) hpl hK6
      (RegIs.of_saved hS rfl (regIs_lit (y := .r14) hm5 rfl))
      (RegIs.of_saved hS rfl (regIs_lit (y := .rbx) hm5 rfl))
      (RegIs.of_saved hS rfl (regIs_ptr (y := .r13) hm5 rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm5 rfl h15))
      (RegIs.of_saved hS rfl (regIs_label (y := .r12) hm5 rfl))
      (kept2 (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]) h40)
      (kept2 (by len_tac) (by len_tac) hB16) (kept2 (by len_tac) (by len_tac) hB0')
      (BytesAt.cat (kept2 (by rw [length_pp]; omega) (by rw [length_pp]; omega) hpp) hA6
        (by rw [length_pp]))
      (kept2 (by omega) (by omega) hP') cont)

/-- **`b19`**: step `pos`'s address at `144`, the payload (the value `v`, the chain index) at
`1304`, `memset` of hasher B; then `b20`. -/
theorem seg_b19 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {i pos : Nat}
    (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 16) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E i m) (hR : Regs r m i pos)
    (hval : BytesAt m.dmem (r.off 64) v)
    (cont : StepCont r x E i pos
      (r.pp ++ address ((tweak 1 0 r.e).withStep pos) ++ (v ++ u128Bytes i)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc b19Offset⟩ := by
  obtain ⟨⟨h15, hbx, h12, h13, hbp⟩, hdx, h14⟩ := hR
  have hwf := r.frame_wf hpre hK.1.2.2.2 (fun _ ↦ 0) (r.pc b20Offset).toBitVec
  have hm := match_frameS hpre hK.1 (ret := (r.pc b20Offset).toBitVec)
    (k := [(.r15, .ptr 0 280), (.rbx, .label "memset")]) ⟨known_ptr h15, hbx, trivial⟩
  refine blk r hp b19_in_code (List.cons_ne_nil _ _) run_b19 hwf (fun _ _ ↦ rfl) hm
    fun st hm1 hpc ↦ ?_
  have hK1 := KeepC.of_block hpre hx hE hK hm1 hwf (by decide +kernel) rfl
  -- the payload: the value, then `i` as a `u128`
  have q1 := frame_copy16 hm1 (o := 1304) (o' := 64) (by decide) (by decide +kernel)
    (by decide +kernel) hv hval
  have q2 := frame_write_word hm1 (o := 1320) (v := .reg .rdx) (w := i.toUInt64) (by decide)
    (by decide +kernel) hdx
  have q3 := frame_write_val hm1 (o := 1328) (n := 8) (v := .lit 0) (by decide) (by decide +kernel)
  rw [show (Sym.lit 0).eval (r.env m (fun _ ↦ 0) (r.pc b20Offset).toBitVec) = BitVec.ofNat 64 0
    from rfl, bytes_zero] at q3
  have hpl : BytesAt st.data.dmem (r.off 1304) (v ++ u128Bytes i) :=
    BytesAt.cat q1 (BytesAt.cat q2 q3 (by simp [NativeRustc.length_wordBytes])) (by rw [hv])
  -- the address
  have p1 := frame_write_val hm1 (o := 144) (n := 4) (v := .un .trunc .W32 (.reg .r13)) (by decide)
    (by decide +kernel)
  have p2 := frame_write_val hm1 (o := 148) (n := 2) (v := .lit 0) (by decide) (by decide +kernel)
  have p3 := frame_write_val hm1 (o := 150) (n := 1) (v := .lit 0) (by decide) (by decide +kernel)
  have p4 := frame_write_val hm1 (o := 151) (n := 1) (v := stepByteSym) (by decide)
    (by decide +kernel)
  have p5 := frame_write_val hm1 (o := 152) (n := 8) (v := .lit 0) (by decide) (by decide +kernel)
  have e1 : (Sym.un .trunc .W32 (.reg .r13)).eval (r.env m (fun _ ↦ 0) (r.pc b20Offset).toBitVec) =
      UnOp.apply .trunc .W32 (BitVec.ofNat 64 r.e.toNat) := by
    show UnOp.apply .trunc .W32 (m.regs.get64 .r13) = _
    rw [show m.regs.get64 .r13 = r.eReg from h13]
    rfl
  have e0 : (Sym.lit 0).eval (r.env m (fun _ ↦ 0) (r.pc b20Offset).toBitVec) = BitVec.ofNat 64 0 :=
    rfl
  rw [e1, bytes_trunc32] at p1
  rw [e0, bytes_zero] at p2 p3 p5
  rw [bytes_stepByte (env := r.env m (fun _ ↦ 0) (r.pc b20Offset).toBitVec) hpos h14] at p4
  have hadr : BytesAt st.data.dmem (r.off 144) (address ((tweak 1 0 r.e).withStep pos)) := by
    rw [address_step]
    exact BytesAt.cat p1 (BytesAt.cat p2 (BytesAt.cat p3 (BytesAt.cat p4 p5 rfl) rfl) rfl) rfl
  have h0 : Run.RegIs st.data .rdi (r.off 280) := regIs_ptr hm1 rfl
  have h1 := toNat_of_lit hm1 (y := .rsi) (c := 0) rfl (by decide)
  have h2 := toNat_of_lit hm1 (y := .rdx) (c := 344) rfl (by decide)
  refine call_then hpc hc.2.1 (r.memset_pre hpre hK1.1 h0 h2 (by decide))
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [h1] at hz
  have hK2 := Keep.of_call hpre hx hE hK1 hS hrsp2 (a := 280) (n := 344)
    (by unfold Scratch; omega) (by decide) hout
  have kept2 := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4776)
      (hd : o + bs.length ≤ 280 ∨ 624 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    kept_of_call hpre hK1.1 (a := 280) (n := 344) (by unfold Scratch; omega) (by decide) hout
      ho hd h
  have hz0 : BytesAt st2.data.dmem (r.off 280) (List.replicate 200 0) := by
    have := take_of_bytesAt hz 200
    rwa [List.take_replicate, show min 200 344 = 200 from rfl] at this
  have hz616 : BytesAt st2.data.dmem (r.off 616) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
    rw [bytes_zero]
    have := BytesAt.slice hz 336 8
    rw [Run.off_add, List.drop_replicate, List.take_replicate] at this
    exact this
  have hlenA : (address ((tweak 1 0 r.e).withStep pos)).length = 16 := by
    simp [address_step, length_u32Bytes]
  have hlenP : (v ++ u128Bytes i).length = 32 := by
    simp [hv, u128Bytes, NativeRustc.length_wordBytes]
  exact pc_at (a := r.pc b20Offset) (by rw [hpc2]; rfl)
    (seg_b20 hp hc hpre hx hE hpos hlenA hlenP hK2
      (RegIs.of_saved hS rfl (regIs_reg hm1 rfl h14)) (RegIs.of_saved hS rfl (regIs_ptr hm1 rfl))
      (RegIs.of_saved hS rfl (regIs_reg hm1 rfl hbp)) (RegIs.of_saved hS rfl (regIs_reg hm1 rfl h12))
      hz616 hz0 (kept2 (by rw [hlenA]; decide) (by rw [hlenA]; decide) hadr)
      (kept2 (by rw [hlenP]; decide) (by rw [hlenP]; decide) hpl) cont)

end

end NativeRustcX64.XmssVerifyProof.Chains

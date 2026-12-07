module

public import NativeRustcArm.XmssVerify.Chains.StepMid

/-!
# A chain's step, its head: the address, the payload, `P` and the address absorbed

`b17` builds the step's address at `4528` and its payload at `3768`, then `memset`s hasher B
(`seg_b17`); `b18` to `b25` buffer `P` in B and copy the address after it (`seg_b18`); then
`StepMid`, `StepTail`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A step's address: `e`, `0, 0, 0`, the type `1` with the position, 8 zero bytes. -/
theorem address_chain (e : UInt32) (pos : Nat) :
    address ((tweak 1 0 e).withStep pos) =
      u32Bytes e ++ (([0, 0] : List UInt8) ++ (([0] : List UInt8) ++ ([(1 : UInt8) ||| pos.toUInt8 <<< 5] ++ List.replicate 8 0))) := by
  simp only [address, tweak, Tweak.withStep, List.append_assoc]
  rfl

/-- `e`'s four bytes, those of its word. -/
theorem u32Bytes_byteOf (e : UInt32) :
    (List.range 4).map (byteOf e.toUInt64.toBitVec) = u32Bytes e := by
  simp only [u32Bytes, leBytes]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [byteOf, UInt64.toNat_toBitVec, UInt32.toNat_toUInt64, Nat.pow_mul]

/-- The address's type byte: `1 | pos << 5`. -/
theorem byte_type {pos : Nat} (hpos : pos ≤ 2) :
    (List.range 1).map (byteOf (BinOp.apply .orr .W32 (BitVec.ofNat 64 1)
      (UnOp.apply (.shift .LSL 5) .W32 (BitVec.ofNat 64 pos)))) = [(1 : UInt8) ||| pos.toUInt8 <<< 5] := by
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals rfl

/-- The public parameter `P`, the key's bytes `16 .. 32`, at `32`. -/
theorem pp_bytes {r : Run} {m : MachineData} (hI : r.Inputs m) : BytesAt m.dmem (r.off 32) r.pp := by
  have := BytesAt.slice hI.1 16 16
  rwa [r.off_add, List.take_of_length_le (by simp [length_pkB])] at this

theorem length_pp (r : Run) : r.pp.length = 16 := by
  show (r.pkB.drop 16).length = 16
  simp [length_pkB]

theorem length_address (tw : Tweak) : (address tw).length = 16 := by
  simp [address, length_u32Bytes]

theorem length_u128Bytes (i : Nat) : (u128Bytes i).length = 16 := by
  simp [u128Bytes, length_wordBytes]

variable [NativeRustcArm.Host] {r : Run}

/-- **`b18` to `b25`**: `P` buffered in B, the address copied after it; then `b26`. -/
theorem seg_b18 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {A pay : List UInt8} (hA : A.length = 16) (hpay : pay.length = 32)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hR : Regs m pos i)
    (h26 : Run.RegIs m .X26 (r.off 16))
    (hBz : BytesAt m.dmem (r.off 1616) (List.replicate 344 0))
    (hAd : BytesAt m.dmem (r.off 4528) A) (hP : BytesAt m.dmem (r.off 3768) pay)
    (cont : StepCont r x E pos i (r.pp ++ A ++ pay) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b18Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have h0 : BytesAt m.dmem (r.off 1952) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
    have := BytesAt.slice hBz 336 8
    rw [r.off_add] at this
    exact this
  have hm := match_withLit (match_frameS hpre hK (k := [(.X26, .ptr 0 16)])
    ⟨known_ptr h26, trivial⟩) rfl h0
  refine blk r hp b18_in_code (List.cons_ne_nil _ _) run_b18 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b21Offset) ((pc_true hpc).trans (labelAt r hp b21_in_code rfl)) ?_
  refine blk r hp b21_in_code (List.cons_ne_nil _ _) (exec_after run_b18 run_b21) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b23Offset) (hpc2.trans (labelAt r hp b23_in_code rfl)) ?_
  refine blk r hp b23_in_code (List.cons_ne_nil _ _) (exec_after run_b21 run_b23) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b24Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b24_in_code (List.cons_ne_nil _ _) (exec_after run_b23 run_b24) hwf hm3
    fun st4 hm4 hpc4 ↦ ?_
  refine pc_at (a := r.pc b25Offset) ((pc_false hpc4).trans rfl) ?_
  refine blk r hp b25_in_code (List.cons_ne_nil _ _) (exec_after run_b24 run_b25) hwf hm4
    fun st5 hm5 hpc5 ↦ ?_
  have hK5 := Keep.of_block hpre hx hE hK hm5 hwf (by decide +kernel)
  have hpp := frame_copy16 hm5 (o := 1816) (o' := 32) (by decide) (by decide +kernel)
    (by decide +kernel) (bs := r.pp) (length_pp r) (pp_bytes hK.2.1)
  have hL16 := frame_write_lit hm5 (o := 1952) (n := 8) (c := 16) (by decide) (by decide +kernel)
  have hB0 : BytesAt m.dmem (r.off 1616) (List.replicate 200 0) := by
    have := take_of_bytesAt hBz 200
    rwa [List.take_replicate, show min 200 344 = 200 from rfl] at this
  have hB0' := r.bytesAt_kept hpre hm5 hwf (by len_tac) hB0 (by decide +kernel)
  have hAd' := r.bytesAt_kept hpre hm5 hwf (by omega) hAd (by rw [hA]; decide +kernel)
  have hP' := r.bytesAt_kept hpre hm5 hwf (by omega) hP (by rw [hpay]; decide +kernel)
  have h0 : Run.RegIs st5.data .X0 (r.off 1832) := regIs_ptr hm5 rfl
  have h1 : Run.RegIs st5.data .X1 (r.off 4528) := regIs_ptr hm5 rfl
  have h2 := x2_eq hm5 (c := 16) rfl (by decide)
  have h20 : Run.RegIs st5.data .X20 (r.off 4528) := regIs_ptr hm5 rfl
  have h21 : Run.RegIs st5.data .X21 (BitVec.ofNat 64 16) := regIs_lit hm5 rfl
  have h22 : Run.RegIs st5.data .X22 (BitVec.ofNat 64 16) := regIs_lit hm5 rfl
  have hR5 : Regs st5.data (pos + 1) i := by
    refine ⟨?_, regIs_reg hm5 rfl hR.2⟩
    unfold Run.RegIs
    rw [hm5.regs .X24 _ rfl]
    have h24 : (r.env m).regs .X24 = BitVec.ofNat 64 pos := hR.1
    sym_simp
    rw [h24, BitVec.ofNat_add]
  refine call_then hpc5 hc.1 (r.memcpy_pre hpre hK5.1 h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st6 hpc6 hpost ↦ ?_
  obtain ⟨hc6, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK6 := Keep.of_call hpre hx hE hK5 hS (a := 1832) (n := 16) (by unfold Scratch; omega)
    (by decide) hout
  have hAd6 : BytesAt st6.data.dmem (r.off 1832) A := copy_slice (c := 0) hc6 (by omega) hAd'
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4784)
      (hd : o + bs.length ≤ 1832 ∨ 1848 ≤ o) (h : BytesAt st5.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK5.1 (a := 1832) (n := 16) (by decide) (by decide) hout ho hd h
  exact pc_at (a := r.pc b26Offset) (by rw [hpc6]; rfl)
    (seg_b26 hp hc hpre hx hE hpos (PA := r.pp ++ A) (by simp [length_pp, hA]) hpay hK6
      (Regs.of_saved hS hR5) (RegIs.of_saved hS rfl h20) (RegIs.of_saved hS rfl h21)
      (RegIs.of_saved hS rfl h22) (kept (by len_tac) (by len_tac) hL16)
      (kept (by len_tac) (by len_tac) hB0')
      (BytesAt.cat (kept (by rw [length_pp]; omega) (by rw [length_pp]; omega) hpp) hAd6
        (by rw [length_pp]))
      (kept (by omega) (by omega) hP') cont)

/-- **`b17`**: the step's address at `4528`, the payload (the chain's value, its index, zeros) at
`3768`, `memset` of hasher B; then `b18`. -/
theorem seg_b17 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 64) (hE : E.length ≤ 1024) {pos i : Nat}
    (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 16) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hR : Regs m pos i) (h26 : Run.RegIs m .X26 (r.off 16))
    (hval : BytesAt m.dmem (r.off 3752) v)
    (cont : StepCont r x E pos i
      (r.pp ++ address ((tweak 1 0 r.e).withStep pos) ++ (v ++ u128Bytes i)) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b17Offset⟩ := by
  have hwf := r.frame_wf hpre hK.1 (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b17_in_code (List.cons_ne_nil _ _) run_b17 hwf hm fun st hm1 hpc ↦ ?_
  have hK1 := Keep.of_block hpre hx hE hK hm1 hwf (by decide +kernel)
  -- the address
  have hld8 : (r.env m).load 0 8 8 = r.e.toUInt64.toBitVec := by
    have hb : BytesAt m.dmem (r.base + BitVec.ofNat 64 8) (wordBytes r.e.toUInt64) := hK.2.2.2.1
    rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) hb, ofInt_ofBytes_wordBytes]
  have p1 := frame_write_val hm1 (o := 4528) (n := 4) (v := .load 0 8 8) (by decide)
    (by decide +kernel)
  rw [show Sym.eval (r.env m) (.load 0 8 8) = (r.env m).load 0 8 8 from rfl, hld8,
    u32Bytes_byteOf] at p1
  have p2 := frame_write_lit hm1 (o := 4532) (n := 2) (c := 0) (by decide) (by decide +kernel)
  have p3 := frame_write_lit hm1 (o := 4534) (n := 1) (c := 0) (by decide) (by decide +kernel)
  have p4 := frame_write_val hm1 (o := 4535) (n := 1)
    (v := .bin .orr .W32 (.lit 1) (.un (.shift .LSL 5) .W32 (.reg .X24))) (by decide)
    (by decide +kernel)
  have h24 : (Sym.bin .orr .W32 (.lit 1) (.un (.shift .LSL 5) .W32 (.reg .X24))).eval (r.env m) =
      BinOp.apply .orr .W32 (BitVec.ofNat 64 1)
        (UnOp.apply (.shift .LSL 5) .W32 (BitVec.ofNat 64 pos)) := by
    have h : (r.env m).regs .X24 = BitVec.ofNat 64 pos := hR.1
    show BinOp.apply .orr .W32 (BitVec.ofNat 64 1)
      (UnOp.apply (.shift .LSL 5) .W32 ((r.env m).regs .X24)) = _
    rw [h]
  rw [h24, byte_type hpos] at p4
  have p5 := frame_write_lit hm1 (o := 4536) (n := 8) (c := 0) (by decide) (by decide +kernel)
  rw [show (List.range 2).map (byteOf (BitVec.ofNat 64 0)) = [0, 0] from rfl] at p2
  rw [show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] from rfl] at p3
  rw [show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 from rfl] at p5
  have hadr : BytesAt st.data.dmem (r.off 4528) (address ((tweak 1 0 r.e).withStep pos)) := by
    rw [address_chain]
    exact BytesAt.cat p1 (BytesAt.cat p2 (BytesAt.cat p3 (BytesAt.cat p4 p5 rfl) rfl) rfl) rfl
  -- the payload
  have q1 := frame_copy16 hm1 (o := 3768) (o' := 3752) (by decide) (by decide +kernel)
    (by decide +kernel) hv hval
  have q2 := frame_write_val hm1 (o := 3784) (n := 8) (v := .reg .X27) (by decide)
    (by decide +kernel)
  rw [show Sym.eval (r.env m) (.reg .X27) = BitVec.ofNat 64 i from hR.2,
    ← Hasher.wordBytes_ofBitVec] at q2
  have q3 := frame_write_lit hm1 (o := 3792) (n := 8) (c := 0) (by decide) (by decide +kernel)
  rw [show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 from rfl] at q3
  have hpay : BytesAt st.data.dmem (r.off 3768) (v ++ u128Bytes i) :=
    BytesAt.cat q1 (BytesAt.cat q2 q3 rfl) (by rw [hv])
  have h0 : Run.RegIs st.data .X0 (r.off 1616) := regIs_ptr hm1 rfl
  have h2 := x2_eq hm1 (c := 344) rfl (by decide)
  have hR1 := Regs.of_block hm1 rfl rfl hR
  have h26' := regIs_reg hm1 rfl h26
  refine call_then hpc hc.2.1 (r.memset_pre hpre hK1.1 h0 h2 (by decide)) fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [x1_zero hm1 rfl] at hz
  have hK2 := Keep.of_call hpre hx hE hK1 hS (a := 1616) (n := 344) (by unfold Scratch; omega)
    (by decide) hout
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 4784)
      (hd : o + bs.length ≤ 1616 ∨ 1960 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK1.1 (a := 1616) (n := 344) (by decide) (by decide) hout ho hd h
  exact pc_at (a := r.pc b18Offset) (by rw [hpc2]; rfl)
    (seg_b18 hp hc hpre hx hE hpos (length_address _) (by simp [hv, length_u128Bytes]) hK2
      (Regs.of_saved hS hR1) (RegIs.of_saved hS rfl h26') hz
      (kept (by rw [length_address]; decide) (by rw [length_address]; decide) hadr)
      (kept (by simp [hv, length_u128Bytes]) (by simp [hv, length_u128Bytes]) hpay) cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

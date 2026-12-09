module

public import NativeRustcArm.XmssVerify.Chains.StepMid

/-!
# A chain's step, its head: the address, the value, `P` and the address absorbed

`b12` builds the step's address `adrs 0 e i pos` at `5056` and copies the value to `5024`, then
`memset`s hasher A (`seg_b12`); `b13` to `b20` buffer `P` in A, count the position, and copy the
address after it (`seg_b13`); then `StepMid`, `StepTail`.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

public section

/-- A chain step's address: the layer, tree and type bytes, `e`, the chain, the position. -/
theorem adrs_chain (e i pos : UInt32) :
    adrs 0 e i pos = [0] ++ List.replicate 8 0 ++ [0] ++ be32 e ++ be32 i ++ be32 pos := rfl

variable [NativeRustcArm.Host] {r : Run}

/-- **`b13` to `b20`**: `P` buffered in A, the position counted, the address copied after `P`;
then `b21`. -/
theorem seg_b13 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {A v : List UInt8} (hA : A.length = 22) (hv : v.length = 18)
    {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m) (hP : Pos r m pos i)
    (hz : BytesAt m.dmem (r.off 1960) (List.replicate 344 0))
    (hAd : BytesAt m.dmem (r.off 5056) A) (hval : BytesAt m.dmem (r.off 5024) v)
    (cont : StepCont r x E pos i (r.pp ++ A ++ v) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b13Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hL0 : BytesAt m.dmem (r.off 2296) ((List.range 8).map (byteOf (BitVec.ofNat 64 0))) := by
    have := BytesAt.slice hz 336 8
    rw [r.off_add] at this
    exact this
  have hm := match_withLit (match_frameS hpre hK (k := []) trivial) rfl hL0
  refine blk r hp b13_in_code (List.cons_ne_nil _ _) run_b13 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b16Offset) ((pc_true hpc).trans (labelAt r hp b16_in_code rfl)) ?_
  refine blk r hp b16_in_code (List.cons_ne_nil _ _) (exec_after run_b13 run_b16) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b18Offset) (hpc2.trans (labelAt r hp b18_in_code rfl)) ?_
  refine blk r hp b18_in_code (List.cons_ne_nil _ _) (exec_after run_b16 run_b18) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  refine pc_at (a := r.pc b19Offset) ((pc_false hpc3).trans rfl) ?_
  refine blk r hp b19_in_code (List.cons_ne_nil _ _) (exec_after run_b18 run_b19) hwf hm3
    fun st4 hm4 hpc4 ↦ ?_
  refine pc_at (a := r.pc b20Offset) ((pc_false hpc4).trans rfl) ?_
  refine blk r hp b20_in_code (List.cons_ne_nil _ _) (exec_after run_b19 run_b20) hwf hm4
    fun st5 hm5 hpc5 ↦ ?_
  have hK5 := Keep.of_block hpre hx hE hK hm5 hwf (by decide +kernel)
  have hpp : BytesAt st5.data.dmem (r.off 2160) r.pp :=
    copy18 hm5 (k := 0) (b := r.base) (sz := 5664) rfl (o := 2160) (by decide) (k' := 0)
      (o' := 42) (by decide +kernel) (by decide +kernel) (by decide +kernel) (length_pp r)
      (pp_at hK.inputs)
  have hL18 := frame_write_lit hm5 (o := 2296) (n := 8) (c := 18) (by decide) (by decide +kernel)
  have hA0 : BytesAt m.dmem (r.off 1960) (List.replicate 200 0) := by
    have := take_of_bytesAt hz 200
    rwa [List.take_replicate, show min 200 344 = 200 from rfl] at this
  have hA0' := r.bytesAt_kept hpre hm5 hwf (by len_tac) hA0 (by decide +kernel)
  have hAd' := r.bytesAt_kept hpre hm5 hwf (by omega) hAd (by rw [hA]; decide +kernel)
  have hval' := r.bytesAt_kept hpre hm5 hwf (by omega) hval (by rw [hv]; decide +kernel)
  have h0 : Run.RegIs st5.data .X0 (r.off 2178) := regIs_ptr hm5 rfl
  have h1 : Run.RegIs st5.data .X1 (r.off 5056) := regIs_ptr hm5 rfl
  have h2 := x2_eq hm5 (c := 22) rfl (by decide)
  have h21 : Run.RegIs st5.data .X21 (BitVec.ofNat 64 22) := regIs_lit hm5 rfl
  have h22 : Run.RegIs st5.data .X22 (BitVec.ofNat 64 22) := regIs_lit hm5 rfl
  have hP5 : Pos r st5.data (pos + 1) i := by
    refine ⟨?_, regIs_reg hm5 rfl hP.x27,
      r.bytesAt_kept hpre hm5 hwf (by rw [length_be32]; omega) hP.idx
        (by rw [length_be32]; decide +kernel)⟩
    unfold Run.RegIs
    rw [hm5.regs .X25 _ rfl]
    have h25 : (r.env m).regs .X25 = BitVec.ofNat 64 pos := hP.x25
    sym_simp
    rw [h25, BitVec.ofNat_add]
  refine call_then hpc5 hc.1 (r.memcpy_pre hpre hK5.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st6 hpc6 hpost ↦ ?_
  obtain ⟨hc6, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK6 := Keep.of_call hpre hx hE hK5 hS (a := 2178) (n := 22) (by unfold Scratch; omega)
    (by decide) hout
  have hAd6 : BytesAt st6.data.dmem (r.off 2178) A := copy_slice (c := 0) hc6 (by omega) hAd'
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5664)
      (hd : o + bs.length ≤ 2178 ∨ 2200 ≤ o) (h : BytesAt st5.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK5.frame (a := 2178) (n := 22) (by decide) (by decide) hout ho hd h
  have hpp' := kept (by rw [length_pp]; omega) (by rw [length_pp]; omega) hpp
  exact pc_at (a := r.pc b21Offset) (by rw [hpc6]; rfl)
    (seg_b21 hp hc hpre hx hE hpos (PA := r.pp ++ A) (by simp [length_pp, hA]) hv hK6
      (Pos.of_call hpre hK5.frame hS (by decide) (by decide) (by decide) hout hP5)
      (RegIs.of_saved hS rfl h21) (RegIs.of_saved hS rfl h22)
      (kept (by len_tac) (by len_tac) hL18) (kept (by len_tac) (by len_tac) hA0')
      (BytesAt.cat hpp' hAd6 (by rw [length_pp]))
      (kept (by omega) (by omega) hval') cont)

/-- **`b12`**: the step's address at `5056`, the value copied to `5024`, `memset` of hasher A;
then `b13`. -/
theorem seg_b12 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 18) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos r m pos i)
    (h28 : Run.RegIs m .X28 (r.off 3256)) (hval : BytesAt m.dmem (r.off 5000) v)
    (cont : StepCont r x E pos i (r.pp ++ adrs 0 r.e i.toUInt32 pos.toUInt32 ++ v) R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b12Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X28, .ptr 0 3256)]) ⟨known_ptr h28, trivial⟩
  refine blk r hp b12_in_code (List.cons_ne_nil _ _) run_b12 hwf hm fun st hm1 hpc ↦ ?_
  have hK1 := Keep.of_block hpre hx hE hK hm1 hwf (by decide +kernel)
  have hpay : BytesAt st.data.dmem (r.off 5024) v :=
    copy18 hm1 (k := 0) (b := r.base) (sz := 5664) rfl (o := 5024) (by decide) (k' := 0)
      (o' := 5000) (by decide +kernel) (by decide +kernel) (by decide +kernel) hv hval
  -- the address
  have p1 := frame_write_lit hm1 (o := 5056) (n := 1) (c := 0) (by decide) (by decide +kernel)
  have p2 := frame_write_lit hm1 (o := 5057) (n := 8) (c := 0) (by decide) (by decide +kernel)
  have p3 := frame_write_lit hm1 (o := 5065) (n := 1) (c := 0) (by decide) (by decide +kernel)
  rw [show (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] from rfl] at p1 p3
  rw [show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = List.replicate 8 0 from rfl] at p2
  have p4 := frame_write_load hm1 (o := 5066) (o' := 20) (n := 4) (by decide) (by decide +kernel)
    (length_be32 _) (by decide) hK.be
  have p5 := frame_write_load hm1 (o := 5070) (o' := 16) (n := 4) (by decide) (by decide +kernel)
    (length_be32 _) (by decide) hP.idx
  have p6 := frame_write_val hm1 (o := 5074) (n := 4) (v := .un .rev .W32 (.reg .X25)) (by decide)
    (by decide +kernel)
  have h25 : (r.env m).regs .X25 = BitVec.ofNat 64 pos := hP.x25
  rw [show Sym.eval (r.env m) (.un .rev .W32 (.reg .X25)) =
      UnOp.apply .rev .W32 ((r.env m).regs .X25) from rfl, h25, rev_bytes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at p6
  have hadr : BytesAt st.data.dmem (r.off 5056) (adrs 0 r.e i.toUInt32 pos.toUInt32) := by
    rw [adrs_chain]
    exact BytesAt.cat (BytesAt.cat (BytesAt.cat (BytesAt.cat (BytesAt.cat p1 p2 rfl) p3 rfl) p4
      rfl) p5 (by simp [length_be32])) p6 (by simp [length_be32])
  have h0 : Run.RegIs st.data .X0 (r.off 1960) := regIs_ptr hm1 rfl
  have h2 := x2_eq hm1 (c := 344) rfl (by decide)
  have hP1 := Pos.of_block hpre hm1 hwf rfl rfl (by decide +kernel) hP
  refine call_then hpc hc.2.1 (r.memset_pre hpre hK1.frame h0 h2 (by decide))
    fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
  rw [x1_zero hm1 rfl] at hz
  have hK2 := Keep.of_call hpre hx hE hK1 hS (a := 1960) (n := 344) (by unfold Scratch; omega)
    (by decide) hout
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 5664)
      (hd : o + bs.length ≤ 1960 ∨ 2304 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hK1.frame (a := 1960) (n := 344) (by decide) (by decide) hout ho hd h
  exact pc_at (a := r.pc b13Offset) (by rw [hpc2]; rfl)
    (seg_b13 hp hc hpre hx hE hpos (length_adrs _ _ _ _) hv hK2
      (Pos.of_call hpre hK1.frame hS (by decide) (by decide) (by decide) hout hP1) hz
      (kept (by rw [length_adrs]; decide) (by rw [length_adrs]; decide) hadr)
      (kept (by omega) (by omega) hpay) cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

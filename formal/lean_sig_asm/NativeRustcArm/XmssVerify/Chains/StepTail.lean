module

public import NativeRustcArm.XmssVerify.Chains.Keep
public import NativeRustcArm.InlineTh.Final

/-!
# A chain's step, its end: the finalize's state, the padded block, the new value

From hasher A's 58 buffered bytes `T` at `2168` and its zero state at `1968`: `b29`, `b25`, `b32`
count the buffer and copy the state to `4744` (`seg_b29`), `b33`, `b34` zero the block at `4944`
and copy `T` into it (`seg_b33`), `b35` pads it, XORs it into the state and calls `keccak_f`
(`seg_b35`), `b36` copies the first 18 bytes to the chain's value at `4664` and goes back to the
step's head `b12` or on to `b37` (`seg_b36`), which jumps to the chain's end `b9` (`seg_b37`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
open NativeRustcArm.InlineTh

@[expose] public section

/-- `AND` with `0xffff` keeps the two low bytes. -/
theorem byteOf_and_ffff (x : BitVec 64) {t : Nat} (ht : t < 2) :
    byteOf (BinOp.apply .and .W64 x (BitVec.ofNat 64 65535)) t = byteOf x t := by
  have h : (BinOp.apply .and .W64 x (BitVec.ofNat 64 65535)).toNat = x.toNat % 2 ^ 16 := by
    sym_simp
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 65535).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofNat', h]
  interval_cases t <;> omega

/-- The two bytes of a word `AND` `0xffff`: its first two. -/
theorem bytes_and_ffff (x : BitVec 64) :
    (List.range 2).map (byteOf (BinOp.apply .and .W64 x (BitVec.ofNat 64 65535))) =
      ((List.range 8).map (byteOf x)).take 2 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.take_succ_cons, List.take_zero]
  rw [byteOf_and_ffff x (by decide), byteOf_and_ffff x (by decide)]

variable [NativeRustcArm.Host] {r : Run}

/-- What follows a step that leaves the chain's value the first 18 bytes of the hash of the padded
`T`: from the frame's state after `b36`, at `b12` for the next step or `b37` after position 2. -/
def StepCont (r : Run) (x E : List UInt8) (pos i : Nat) (T : List UInt8)
    (R : MachineState → Prop) : Prop :=
  ∀ m', Keep r x E m' → Pos m' (pos + 1) i → Run.RegIs m' .X28 (r.off 3264) →
    BytesAt m'.dmem (r.off 4664)
      ((Keccak.keccakF (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T))).take 18) →
    Eventually (step1 NativeRustcArm.Host.exe) R
      ⟨m', if pos + 1 = 3 then r.pc b37Offset else r.pc b12Offset⟩

/-- **`b37`**: on to the chain's end `b9`. -/
theorem seg_b37 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat} {v : List UInt8}
    (hv : v.length = 18) {R : MachineState → Prop} {m : MachineData} (hK : Keep r x E m)
    (hP : Pos m pos i) (h28 : Run.RegIs m .X28 (r.off 3264))
    (hval : BytesAt m.dmem (r.off 4664) v)
    (cont : ∀ m', Keep r x E m' → Pos m' pos i → Run.RegIs m' .X28 (r.off 3264) →
      BytesAt m'.dmem (r.off 4664) v →
      Eventually (step1 NativeRustcArm.Host.exe) R ⟨m', r.pc b9Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b37Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b37_in_code (List.cons_ne_nil _ _) run_b37 hwf hm fun st hm' hpc ↦ ?_
  exact pc_at (hpc.trans (labelAt r hp b9_in_code rfl))
    (cont _ (Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel))
      (Pos.of_block hm' rfl rfl rfl hP) (regIs_reg hm' rfl h28)
      (r.bytesAt_kept hpre hm' hwf (by omega) hval (by rw [hv]; decide +kernel)))

/-- **`b36`**: the first 18 bytes of the finalize's state become the chain's value; on to the next
step or, after position 2, to `b37`. -/
theorem seg_b36 (hp : Placed Xmss.XmssVerify.code r.k) (hpre : r.Pre) {x E : List UInt8}
    (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat} (hpos : pos ≤ 2)
    {K : List UInt8} (hK24 : 24 ≤ K.length) {R : MachineState → Prop} {m : MachineData}
    (hK : Keep r x E m) (hP : Pos m (pos + 1) i) (hA : BytesAt m.dmem (r.off 4744) K)
    (cont : ∀ m', Keep r x E m' → Pos m' (pos + 1) i → Run.RegIs m' .X28 (r.off 3264) →
      BytesAt m'.dmem (r.off 4664) (K.take 18) →
      Eventually (step1 NativeRustcArm.Host.exe) R
        ⟨m', if pos + 1 = 3 then r.pc b37Offset else r.pc b12Offset⟩) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b36Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := []) trivial
  refine blk r hp b36_in_code (List.cons_ne_nil _ _) run_b36 hwf hm fun st hm' hpc ↦ ?_
  have hK' := Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel)
  have v1 := frame_copy16 hm' (o := 4664) (o' := 4744) (by decide) (by decide +kernel)
    (by decide +kernel) (bs := K.take 16) (by simp; omega) (take_of_bytesAt hA 16)
  have v2 := frame_write_val hm' (o := 4680) (n := 2)
    (v := .bin .and .W64 (.load 0 4760 8) (.lit 65535)) (by decide) (by decide +kernel)
  have hb8 : BytesAt m.dmem (r.off 4760) ((K.drop 16).take 8) := by
    have := BytesAt.slice hA 16 8
    rwa [r.off_add] at this
  rw [show Sym.eval (r.env m) (.bin .and .W64 (.load 0 4760 8) (.lit 65535)) =
      BinOp.apply .and .W64 ((r.env m).load 0 4760 8) (BitVec.ofNat 64 65535) from rfl,
    bytes_and_ffff, bytes_load hb8 (by simp; omega) (by decide), List.take_take,
    Nat.min_eq_left (by decide)] at v2
  have hval : BytesAt st.data.dmem (r.off 4664) (K.take 18) := by
    rw [show K.take 18 = K.take 16 ++ (K.drop 16).take 2 from List.take_add (i := 16) (j := 2)]
    exact BytesAt.cat v1 v2 (by simp; omega)
  refine pc_at ?_ (cont _ hK' (Pos.of_block hm' rfl rfl rfl hP) (regIs_ptr hm' rfl) hval)
  rw [pc_cond hpc, labelAt r hp b12_in_code rfl]
  have h25 : (r.env m).regs .X25 = BitVec.ofNat 64 (pos + 1) := hP.x25
  sym_simp
  rw [h25]
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals rfl

/-- **`b35`**: the padded block XORed into the finalize's zero state, `keccak_f`; then `b36`. -/
theorem seg_b35 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos m (pos + 1) i)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 58))
    (hA0 : BytesAt m.dmem (r.off 4744) (List.replicate 200 0))
    (hblk : BytesAt m.dmem (r.off 4944) (T ++ List.replicate 78 0))
    (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b35Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X22, .lit 58)]) ⟨known_lit h22, trivial⟩
  refine blk r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf hm fun st hm' hpc ↦ ?_
  have hK1 := Keep.of_block hpre hx hE hK hm' hwf (by decide +kernel)
  have hxor := xorFinal hm' hwf (r := 0) (b := r.base) (sz := 5184) rfl (oA := 4744)
    (oK := 4944) (by decide) (by decide +kernel) hT (by decide) hblk
  have hz : bytesOf m.dmem (r.off 4744) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hA0
    rwa [List.length_replicate] at this
  have hxor' : BytesAt st.data.dmem (r.off 4744)
      (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)) := by
    rw [← hz]
    exact hxor
  have h0 : Run.RegIs st.data .X0 (r.off 4744) := regIs_ptr hm' rfl
  have hP1 := Pos.of_block hm' rfl rfl rfl hP
  refine call_then hpc hc.keccakF (r.keccakF_pre hpre hK1.frame h0 (by decide))
    fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hk2, hout, hS⟩ := r.keccakF_out h0 hpost
  have hK2 := Keep.of_call hpre hx hE hK1 hS (a := 4744) (n := 200) (by unfold Scratch; omega)
    (by decide) hout
  have hlen : (Keccak.xorBlock (List.replicate 200 0) (Keccak.finalBlock T)).length = 200 :=
    Keccak.length_stateBytes _
  rw [← hlen, bytesOf_of_bytesAt hxor'] at hk2
  exact pc_at (a := r.pc b36Offset) (by rw [hpc2]; rfl)
    (seg_b36 hp hpre hx hE hpos (by rw [Keccak.keccakF, Keccak.length_stateBytes]; decide) hK2
      (Pos.of_call hS hP1) hk2 cont)

/-- **`b33`, `b34`**: `4944 .. 5080` zeroed, A's 58 buffered bytes copied there; then `b35`. -/
theorem seg_b33 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos m (pos + 1) i)
    (h22 : Run.RegIs m .X22 (BitVec.ofNat 64 58))
    (hA0 : BytesAt m.dmem (r.off 4744) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 2168) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b33Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_frameS hpre hK (k := [(.X22, .lit 58)]) ⟨known_lit h22, trivial⟩
  refine blk r hp b33_in_code (List.cons_ne_nil _ _) run_b33 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b34Offset) ((pc_false hpc).trans rfl) ?_
  refine blk r hp b34_in_code (List.cons_ne_nil _ _) (exec_after run_b33 run_b34) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  have hK2 := Keep.of_block hpre hx hE hK hm2 hwf (by decide +kernel)
  have hz := frame_write_zero hm2 (o := 5002) (n := 78) (by decide) (by decide +kernel)
  have hA0' := r.bytesAt_kept hpre hm2 hwf (by len_tac) hA0 (by decide +kernel)
  have hB' := r.bytesAt_kept hpre hm2 hwf (by omega) hB (by rw [hT]; decide +kernel)
  have h0 : Run.RegIs st2.data .X0 (r.off 4944) := regIs_ptr hm2 rfl
  have h1 : Run.RegIs st2.data .X1 (r.off 2168) := regIs_ptr hm2 rfl
  have h2 := x2_eq hm2 (c := 58) rfl (by decide)
  have h22' : Run.RegIs st2.data .X22 (BitVec.ofNat 64 58) := regIs_lit hm2 rfl
  have hP2 := Pos.of_block hm2 rfl rfl rfl hP
  refine call_then hpc2 hc.memcpy (r.memcpy_pre hpre hK2.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st3 hpc3 hpost ↦ ?_
  obtain ⟨hc3, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK3 := Keep.of_call hpre hx hE hK2 hS (a := 4944) (n := 58) (by unfold Scratch; omega)
    (by decide) hout
  have hT3 : BytesAt st3.data.dmem (r.off 4944) T := copy_slice (c := 0) hc3 (by omega) hB'
  have hz3 := r.bytesAt_of_call hpre hK2.frame (a := 4944) (n := 58) (by decide) (by decide) hout
    (o := 5002) (by len_tac) (by len_tac) hz
  have hA3 := r.bytesAt_of_call hpre hK2.frame (a := 4944) (n := 58) (by decide) (by decide) hout
    (o := 4744) (by len_tac) (by len_tac) hA0'
  exact pc_at (a := r.pc b35Offset) (by rw [hpc3]; rfl)
    (seg_b35 hp hc hpre hx hE hpos hT hK3 (Pos.of_call hS hP2) (RegIs.of_saved hS rfl h22') hA3
      (BytesAt.cat hT3 hz3 (by rw [hT])) cont)

/-- **`b29`, `b25`, `b32`**: A's `buf_len` 58, its zero state copied to `4744`; then `b33`. -/
theorem seg_b29 (hp : Placed Xmss.XmssVerify.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} (hx : x.length = 72) (hE : E.length ≤ 1296) {pos i : Nat}
    (hpos : pos ≤ 2) {T : List UInt8} (hT : T.length = 58) {R : MachineState → Prop}
    {m : MachineData} (hK : Keep r x E m) (hP : Pos m (pos + 1) i)
    (h21 : Run.RegIs m .X21 (BitVec.ofNat 64 18)) (h28 : Run.RegIs m .X28 (BitVec.ofNat 64 18))
    (hL : BytesAt m.dmem (r.off 2304) ((List.range 8).map (byteOf (BitVec.ofNat 64 40))))
    (hA0 : BytesAt m.dmem (r.off 1968) (List.replicate 200 0))
    (hB : BytesAt m.dmem (r.off 2168) T) (cont : StepCont r x E pos i T R) :
    Eventually (step1 NativeRustcArm.Host.exe) R ⟨m, r.pc b29Offset⟩ := by
  have hwf := r.frame_wf hpre hK.frame (fun _ ↦ 0)
  have hm := match_withLit (match_frameS hpre hK (k := [(.X21, .lit 18), (.X28, .lit 18)])
    ⟨known_lit h21, known_lit h28, trivial⟩) rfl hL
  refine blk r hp b29_in_code (List.cons_ne_nil _ _) run_b29 hwf hm fun st hm1 hpc ↦ ?_
  refine pc_at (a := r.pc b25Offset) ((pc_true hpc).trans (labelAt r hp b25_in_code rfl)) ?_
  refine blk r hp b25_in_code (List.cons_ne_nil _ _) (exec_after run_b29 run_b25) hwf hm1
    fun st2 hm2 hpc2 ↦ ?_
  refine pc_at (a := r.pc b32Offset) ((pc_true hpc2).trans (labelAt r hp b32_in_code rfl)) ?_
  refine blk r hp b32_in_code (List.cons_ne_nil _ _) (exec_after run_b25 run_b32) hwf hm2
    fun st3 hm3 hpc3 ↦ ?_
  have hK3 := Keep.of_block hpre hx hE hK hm3 hwf (by decide +kernel)
  have hA0' := r.bytesAt_kept hpre hm3 hwf (by len_tac) hA0 (by decide +kernel)
  have hB' := r.bytesAt_kept hpre hm3 hwf (by omega) hB (by rw [hT]; decide +kernel)
  have h0 : Run.RegIs st3.data .X0 (r.off 4744) := regIs_ptr hm3 rfl
  have h1 : Run.RegIs st3.data .X1 (r.off 1968) := regIs_ptr hm3 rfl
  have h2 := x2_eq hm3 (c := 200) rfl (by decide)
  have h22 : Run.RegIs st3.data .X22 (BitVec.ofNat 64 58) := regIs_lit hm3 rfl
  have hP3 := Pos.of_block hm3 rfl rfl rfl hP
  refine call_then hpc3 hc.memcpy (r.memcpy_pre hpre hK3.frame h0 h1 h2 (by decide) (by decide)
    (by decide)) fun st4 hpc4 hpost ↦ ?_
  obtain ⟨hc4, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
  have hK4 := Keep.of_call hpre hx hE hK3 hS (a := 4744) (n := 200) (by unfold Scratch; omega)
    (by decide) hout
  have hA4 : BytesAt st4.data.dmem (r.off 4744) (List.replicate 200 0) :=
    copy_slice (c := 0) hc4 (by len_tac) hA0'
  have hB4 := r.bytesAt_of_call hpre hK3.frame (a := 4744) (n := 200) (by decide) (by decide) hout
    (o := 2168) (by omega) (by omega) hB'
  exact pc_at (a := r.pc b33Offset) (by rw [hpc4]; rfl)
    (seg_b33 hp hc hpre hx hE hpos hT hK4 (Pos.of_call hS hP3) (RegIs.of_saved hS rfl h22) hA4
      hB4 cont)

end

end NativeRustcArm.XmssVerifyProof.Chains

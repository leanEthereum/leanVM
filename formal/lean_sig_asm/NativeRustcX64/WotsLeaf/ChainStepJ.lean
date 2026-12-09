module

public import NativeRustcX64.WotsLeaf.ChainStepI

/-!
# A chain's step on x86-64: the head

`b9` builds the step's address at `234`, copies the chain's value to `784` and zeroes the hasher
(`seg_b9`); `b10` follows.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

namespace Run

/-- Step `pos` of chain `i`'s address: the position it leaves (`chain`). -/
def adrsOf (r : Run) (i pos : Nat) : List UInt8 := r.key.adrs 0 i.toUInt32 pos.toUInt32

theorem length_adrsOf (r : Run) (i pos : Nat) : (r.adrsOf i pos).length = 22 := by
  simp [adrsOf, OtsKey.adrs, adrs, length_be32_c, length_be64_c]

end Run

/-- The position's word `BE32(pos)` (`bswap`). -/
theorem bytes_bswap_pos {pos : Nat} (hpos : pos ≤ 2) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 pos))))) = be32 pos.toUInt32 := by
  obtain rfl | rfl | rfl : pos = 0 ∨ pos = 1 ∨ pos = 2 := by omega
  all_goals decide

section
variable [Host] {r : Run}

/-- **`b9`**: the address at `234`, the value copied to `784`, the hasher zeroed; then `b10`. -/
theorem seg_b9 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 72) {i : Nat} {E : List UInt8} (hE : E.length ≤ 1296)
    {pos : Nat} (hpos : pos ≤ 2) {v : List UInt8} (hv : v.length = 18)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 200) (be32 i.toUInt32))
    (h136 : BytesAt m.dmem (r.off 136) v) (hR : r.RegsC pos m)
    (cont : ∀ m', r.StepIn x i E
      ((keccakF (xorBlock (List.replicate 200 0) (finalBlock (r.seed ++ r.adrsOf i pos ++ v)))).take 18)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 3 then r.pcAt b6Offset else r.pcAt b9Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b9Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b10Offset).toBitVec
  have hm := r.match_step hpre hF hS.1 (ret := (r.pcAt b10Offset).toBitVec) (k := stepRegs)
    ⟨hR.1.1, hR.1.2.1, known_ptrS hR.1.2.2, trivial⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hS.1
  refine blk_c r hp b9_in_code (List.cons_ne_nil _ _) run_b9 hwf (fun _ _ ↦ rfl) hm
    fun st hm1 hpc ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm1 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have p0 := fwTrunc8z hm1 (o := 234) (o' := 192) (by decide) (by decide +kernel) k6
  have p1 := fwLoad hm1 (o := 235) (o' := 184) (n := 8) (by decide) (by decide +kernel)
    (length_be64_c _) (by decide) k9
  have p2 := fwVal hm1 (o := 243) (n := 1) (v := .lit 0) (by decide) (by decide +kernel)
  have p3 := fwLoad hm1 (o := 244) (o' := 176) (n := 4) (by decide) (by decide +kernel)
    (length_be32_c _) (by decide) k7
  have p4 := fwLoad hm1 (o := 248) (o' := 200) (n := 4) (by decide) (by decide +kernel)
    (length_be32_c _) (by decide) h200
  have p5 := fwVal hm1 (o := 252) (n := 4)
    (v := .un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.reg .r13)))) (by decide)
    (by decide +kernel)
  have e5 : (Sym.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.reg .r13)))).eval
      (r.envS m (fun _ ↦ 0) (r.pcAt b10Offset).toBitVec) = UnOp.apply .trunc .W32
        (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 pos))) := by
    show UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (UnOp.apply .trunc .W32
      (m.regs.get64 .r13))) = _
    rw [show m.regs.get64 .r13 = BitVec.ofNat 64 pos from hR.2]
  have e2 : (Sym.lit 0).eval (r.envS m (fun _ ↦ 0) (r.pcAt b10Offset).toBitVec) =
      BitVec.ofNat 64 0 := rfl
  rw [e5, bytes_bswap_pos hpos] at p5
  rw [e2] at p2
  have hAd : BytesAt st.data.dmem (r.off 234) (r.adrsOf i pos) := by
    have p2' : BytesAt st.data.dmem (r.off 243) [(0 : UInt8)] := by
      have e : (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [(0 : UInt8)] := by decide
      rwa [e] at p2
    unfold Run.adrsOf OtsKey.adrs adrs
    exact BytesAt.cat_c p0 (BytesAt.cat_c p1 (BytesAt.cat_c p2' (BytesAt.cat_c p3 (BytesAt.cat_c p4 p5
      (by simp [length_be32_c])) (by simp [length_be32_c])) (by simp)) (by simp [length_be64_c]))
      (by simp)
  have hVc : BytesAt st.data.dmem (r.off 784) v :=
    fwCopy18 hm1 (o := 784) (o' := 136) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hv h136
  have h0 : Run.RegIs st.data .rdi (r.off 1048) := regIs_ptrS hm1 rfl
  have h1 := toNat_of_lit hm1 (y := .rsi) (c := 0) rfl (by decide)
  have h2 := toNat_of_lit hm1 (y := .rdx) (c := 344) rfl (by decide)
  refine call_then hpc hc.2.1 (r.memset_pre hpre hC h0 h2 (by decide)) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hz, hout, hSv⟩ := Run.memset_out r h0 h2 hpost
  rw [h1] at hz
  obtain ⟨hF2, hS2, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm1 hwf (by decide +kernel) hC hSv hrsp2
    (a := 1048) (n := 344) (N := 0) (by unfold Scratch; omega) (by decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 3688)
      (hd : o + bs.length ≤ 1048 ∨ 1392 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hC (a := 1048) (n := 344) (N := 0) (by decide) (by decide) hout ho
      (by omega) h
  have hAd' := hBC (o := 234) (bs := r.adrsOf i pos) (by rw [Run.length_adrsOf]; omega)
    (by rw [Run.length_adrsOf]; omega) hAd
  have hVc' := hBC (o := 784) (bs := v) (by omega) (by omega) hVc
  have hZ : BytesAt st2.data.dmem (r.off 1048) (List.replicate 344 0) := hz
  have h1384 : r.WordAt st2.data 1384 (0 : Nat).toUInt64 := by
    have e : ((List.replicate 344 (0 : UInt8)).drop 336).take 8 = wordBytes (0 : Nat).toUInt64 := by
      decide
    have := BytesAt.slice_c hZ 336 8
    rw [e, Run.off_add] at this
    exact this
  have hR2 : r.RegsC pos st2.data :=
    ⟨⟨RegIs.of_saved_c hSv rfl (regIs_label_c hm1 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm1 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl)⟩,
      RegIs.of_saved_c hSv rfl (regIs_reg_c hm1 rfl hR.2)⟩
  exact pc_at_c (a := r.pcAt b10Offset) (by rw [hpc2]; rfl)
    (seg_b10 hp hc hpre hx hE hpos (Run.length_adrsOf r i pos) hv hF2 hS2 h200' hR2 h1384 hAd' hVc'
      hZ cont)

end

end

end NativeRustcX64.WotsLeafProof

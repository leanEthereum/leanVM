module

public import NativeRustcX64.WotsLeaf.ChainStepF

/-!
# A chain's step on x86-64: the buffer's count and the state's copy

`b28`, `b24` and `b32` count the buffer up to 62 bytes and copy the (zero) hasher state to the
finalize's state at `1328` (`seg_b28`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

section
variable [Host] {r : Run}

/-- **`b28`, `b24`, `b32`**: the buffer counted to 62, the state copied to `1328`; then `b33`. -/
theorem seg_b28 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 40) {i : Nat} {E : List UInt8} (hE : E.length ≤ 800)
    {pos : Nat} (hpos : pos ≤ 14) {T : List UInt8} (hT : T.length = 62)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsA m)
    (h1384 : r.WordAt m 864 42) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hbuf : BytesAt m.dmem (r.off 728) T)
    (hZ : BytesAt m.dmem (r.off 528) (List.replicate 200 0))
    (cont : ∀ m', r.StepIn x i E ((keccakF (xorBlock (List.replicate 200 0) (finalBlock T))).take 20)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b6Offset else r.pcAt b9Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b28Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b33Offset).toBitVec
  have hm := r.match_s29 hpre hF hS.1 hR h1384 (ret := (r.pcAt b33Offset).toBitVec)
  refine blk_c r hp b28_in_code (List.cons_ne_nil _ _) run_b28 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at_c (a := r.pcAt b24Offset) ((pc_true_c hpc).trans (labelAt_c r hp b24_in_code rfl)) ?_
  refine blk_c r hp b24_in_code (List.cons_ne_nil _ _) (exec_after run_b28 run_b24) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at_c (a := r.pcAt b32Offset) ((pc_true_c hpc2).trans (labelAt_c r hp b32_in_code rfl)) ?_
  refine blk_c r hp b32_in_code (List.cons_ne_nil _ _) (exec_after run_b24 run_b32) hwf
    (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm3 hwf rfl (frameWrites_of_restOK (by native_decide))
  have h0 : Run.RegIs st3.data .rdi (r.off 1328) := regIs_ptrS hm3 rfl
  have h1 : Run.RegIs st3.data .rsi (r.off 528) := regIs_ptrS hm3 rfl
  have h2 := toNat_of_lit hm3 (y := .rdx) (c := 200) rfl (by native_decide)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hC h0 h1 h2 (by native_decide) (by native_decide) (by native_decide))
    fun st4 hpc4 hrsp4 hpost ↦ ?_
  obtain ⟨hcp, hout, hSv⟩ := Run.memcpy_out r h0 h1 h2 hpost
  have hZ1 : BytesAt st3.data.dmem (r.off 528) (List.replicate 200 0) :=
    r.bytesAt_keptS hpre hm3 hwf (by rw [List.length_replicate]; omega) hZ
      (by rw [List.length_replicate]; native_decide)
  rw [bytesOf_of_bytesAt' hZ1 (List.length_replicate ..)] at hcp
  obtain ⟨hF4, hS4, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm3 hwf (by native_decide) hC hSv hrsp4
    (a := 1328) (n := 200) (N := 0) (by unfold Scratch; omega) (by native_decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2408)
      (hn : Run.noWriteIn _ o bs.length = true) (hd : o + bs.length ≤ 1328 ∨ 1528 ≤ o)
      (h : BytesAt m.dmem (r.off o) bs) ↦
    Run.bytesBC hpre hm3 hwf hC (N := 0) (a := 1328) (n := 200) (by native_decide) hout (by native_decide) ho hn
      (by omega) h
  have hbuf' := hBC (o := 728) (bs := T) (by omega) (by rw [hT]; native_decide) (by omega) hbuf
  have h1384' := r.bytesAt_of_call hpre hC (a := 1328) (n := 200) (N := 0) (by native_decide) (by native_decide)
    hout (o := 864) (bs := wordBytes 62) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 62)
      (fwVal hm3 (o := 864) (n := 8) (v := .lit 62) (by native_decide) (by native_decide)))
  have h120' := hBC (o := 88) (bs := wordBytes (pos + 1).toUInt64)
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]; native_decide)
    (by simp [NativeRustc.length_wordBytes]) h120
  have hZ' := hBC (o := 528) (bs := List.replicate 200 0) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; native_decide) (by rw [List.length_replicate]; omega) hZ
  have hR2 : r.RegsM st4.data :=
    ⟨RegIs.of_saved_c hSv rfl (regIs_lit_c hm3 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm3 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm3 rfl), RegIs.of_saved_c hSv rfl (regIs_ptrS hm3 rfl),
      RegIs.of_saved_c hSv rfl (regIs_lit_c hm3 rfl)⟩
  exact pc_at_c (a := r.pcAt b33Offset) (by rw [hpc4]; rfl)
    (seg_b33 hp hc hpre hx hE hpos hT hF4 hS4 h200' hR2 h1384' h120' hbuf' hcp cont)

end

end

end NativeRustcX64.WotsLeafProof

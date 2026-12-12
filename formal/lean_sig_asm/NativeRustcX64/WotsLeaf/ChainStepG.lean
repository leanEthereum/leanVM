module

public import NativeRustcX64.WotsLeaf.ChainStepF

/-!
# A chain's step on x86-64: the buffer's count and the state's copy

`b27`, `b23` and `b31` count the buffer up to 58 bytes and copy the (zero) hasher state to the
finalize's state at `1144` (`seg_b27`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

section
variable [Host] {r : Run}

/-- **`b27`, `b23`, `b31`**: the buffer counted to 58, the state copied to `1144`; then `b32`. -/
theorem seg_b27 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {pos : Nat} (hpos : pos ≤ 14) {T : List UInt8} (hT : T.length = 58)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsA m)
    (h1384 : r.WordAt m 664 40) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hbuf : BytesAt m.dmem (r.off 528) T)
    (hZ : BytesAt m.dmem (r.off 328) (List.replicate 200 0))
    (cont : ∀ m', r.StepIn x i E ((keccakF (xorBlock (List.replicate 200 0) (finalBlock T))).take 18)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b27Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b32Offset).toBitVec
  have hm := r.match_s29 hpre hF hS.1 hR h1384 (ret := (r.pcAt b32Offset).toBitVec)
  refine blk_c r hp b27_in_code (List.cons_ne_nil _ _) run_b27 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at_c (a := r.pcAt b23Offset) ((pc_true_c hpc).trans (labelAt_c r hp b23_in_code rfl)) ?_
  refine blk_c r hp b23_in_code (List.cons_ne_nil _ _) (exec_after run_b27 run_b23) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at_c (a := r.pcAt b31Offset) ((pc_true_c hpc2).trans (labelAt_c r hp b31_in_code rfl)) ?_
  refine blk_c r hp b31_in_code (List.cons_ne_nil _ _) (exec_after run_b23 run_b31) hwf
    (fun _ _ ↦ rfl) hm2 fun st3 hm3 hpc3 ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm3 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have h0 : Run.RegIs st3.data .rdi (r.off 1144) := regIs_ptrS hm3 rfl
  have h1 : Run.RegIs st3.data .rsi (r.off 328) := regIs_ptrS hm3 rfl
  have h2 := toNat_of_lit hm3 (y := .rdx) (c := 200) rfl (by decide)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hC h0 h1 h2 (by decide) (by decide) (by decide))
    fun st4 hpc4 hrsp4 hpost ↦ ?_
  obtain ⟨hcp, hout, hSv⟩ := Run.memcpy_out r h0 h1 h2 hpost
  have hZ1 : BytesAt st3.data.dmem (r.off 328) (List.replicate 200 0) :=
    r.bytesAt_keptS hpre hm3 hwf (by rw [List.length_replicate]; omega) hZ
      (by rw [List.length_replicate]; decide +kernel)
  rw [bytesOf_of_bytesAt' hZ1 (List.length_replicate ..)] at hcp
  obtain ⟨hF4, hS4, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm3 hwf (by decide +kernel) hC hSv hrsp4
    (a := 1144) (n := 200) (N := 0) (by unfold Scratch; omega) (by decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2072)
      (hn : Run.noWriteIn _ o bs.length = true) (hd : o + bs.length ≤ 1144 ∨ 1344 ≤ o)
      (h : BytesAt m.dmem (r.off o) bs) ↦
    Run.bytesBC hpre hm3 hwf hC (N := 0) (a := 1144) (n := 200) (by decide) hout (by decide) ho hn
      (by omega) h
  have hbuf' := hBC (o := 528) (bs := T) (by omega) (by rw [hT]; decide +kernel) (by omega) hbuf
  have h1384' := r.bytesAt_of_call hpre hC (a := 1144) (n := 200) (N := 0) (by decide) (by decide)
    hout (o := 664) (bs := wordBytes 58) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 58)
      (fwVal hm3 (o := 664) (n := 8) (v := .lit 58) (by decide) (by decide +kernel)))
  have h120' := hBC (o := 88) (bs := wordBytes (pos + 1).toUInt64)
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]; decide +kernel)
    (by simp [NativeRustc.length_wordBytes]) h120
  have hZ' := hBC (o := 328) (bs := List.replicate 200 0) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide +kernel) (by rw [List.length_replicate]; omega) hZ
  have hR2 : r.RegsM st4.data :=
    ⟨RegIs.of_saved_c hSv rfl (regIs_lit_c hm3 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm3 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm3 rfl), RegIs.of_saved_c hSv rfl (regIs_ptrS hm3 rfl),
      RegIs.of_saved_c hSv rfl (regIs_lit_c hm3 rfl)⟩
  exact pc_at_c (a := r.pcAt b32Offset) (by rw [hpc4]; rfl)
    (seg_b32 hp hc hpre hx hE hpos hT hF4 hS4 h200' hR2 h1384' h120' hbuf' hcp cont)

end

end

end NativeRustcX64.WotsLeafProof

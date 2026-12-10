module

public import NativeRustcX64.WotsLeaf.ChainStepE

/-!
# A chain's step on x86-64: the block and the state's copy

`b27`, `b23` and `b31` count the buffer up to 58 bytes and copy the (zero) state to the finalize's
state `B` at `1144` (`seg_b27`); `b32` and `b33` zero the 136-byte block at `648` (`seg_b32`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

namespace Run

variable (r : Run) [Labels]

/-- The registers at `b32`: after the state's copy. -/
def RegsM (m : MachineData) : Prop :=
  RegIs m .rbx (BitVec.ofNat 64 18) ∧ RegIs m .r12 (Labels.label "memcpy").toBitVec ∧
    RegIs m .r14 (r.off 528) ∧ RegIs m .r13 (r.off 1144) ∧ RegIs m .r15 (BitVec.ofNat 64 58)

/-- The registers at `b27`: after the value's copy. -/
def RegsA (m : MachineData) : Prop :=
  RegIs m .rbx (BitVec.ofNat 64 18) ∧ RegIs m .r12 (Labels.label "memcpy").toBitVec ∧
    RegIs m .r14 (r.off 528) ∧ RegIs m .r13 (BitVec.ofNat 64 18) ∧ RegIs m .rbp (r.off 1112)

variable {r}

/-- The state at `b32`. -/
theorem match_s34 (hpre : r.Pre) {m : MachineData} {x : List UInt8} (hF : r.Frame m)
    (hS : r.ChainKeep x m) {ret : BitVec 64} (hR : r.RegsM m) (h1384 : r.WordAt m 664 58) :
    Match (r.envS m (fun _ ↦ 0) ret) s33 m :=
  match_withLitS (r.match_step hpre hF hS (k := [(.rbx, .lit 18), (.r12, .label "memcpy"),
    (.r14, .ptr 0 528), (.r13, .ptr 0 1144), (.r15, .lit 58)])
    ⟨known_lit hR.1, hR.2.1, known_ptrS hR.2.2.1, known_ptrS hR.2.2.2.1, known_lit hR.2.2.2.2,
      trivial⟩) rfl (wordAt_lit h1384)

/-- The state at `b27`. -/
theorem match_s29 (hpre : r.Pre) {m : MachineData} {x : List UInt8} (hF : r.Frame m)
    (hS : r.ChainKeep x m) {ret : BitVec 64} (hR : r.RegsA m) (h1384 : r.WordAt m 664 40) :
    Match (r.envS m (fun _ ↦ 0) ret) s28 m :=
  match_withLitS (r.match_step hpre hF hS (k := [(.rbx, .lit 18), (.r12, .label "memcpy"),
    (.r14, .ptr 0 528), (.r13, .lit 18), (.rbp, .ptr 0 1112)])
    ⟨known_lit hR.1, hR.2.1, known_ptrS hR.2.2.1, known_lit hR.2.2.2.1, known_ptrS hR.2.2.2.2,
      trivial⟩) rfl (wordAt_lit h1384)

end Run

section
variable [Host] {r : Run}

/-- **`b32` and `b33`**: the 136-byte block zeroed; then `b34`. -/
theorem seg_b32 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {pos : Nat} (hpos : pos ≤ 14) {T : List UInt8} (hT : T.length = 58)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsM m)
    (h1384 : r.WordAt m 664 58) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hbuf : BytesAt m.dmem (r.off 528) T)
    (hA : BytesAt m.dmem (r.off 1144) (List.replicate 200 0))
    (cont : ∀ m', r.StepIn x i E ((keccakF (xorBlock (List.replicate 200 0) (finalBlock T))).take 18)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b32Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b34Offset).toBitVec
  have hm := r.match_s34 hpre hF hS.1 hR h1384 (ret := (r.pcAt b34Offset).toBitVec)
  refine blk_c r hp b32_in_code (List.cons_ne_nil _ _) run_b32 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at_c (a := r.pcAt b33Offset) (pc_false_c hpc) ?_
  refine blk_c r hp b33_in_code (List.cons_ne_nil _ _) (exec_after run_b32 run_b33) hwf
    (fun _ _ ↦ rfl) hm1 fun st2 hm2 hpc2 ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm2 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have h0 : Run.RegIs st2.data .rdi (r.off 976) := regIs_ptrS hm2 rfl
  have h2 := toNat_of_lit hm2 (y := .rdx) (c := 136) rfl (by decide)
  have h1 := toNat_of_lit hm2 (y := .rsi) (c := 0) rfl (by decide)
  refine call_then hpc2 hc.2.1 (r.memset_pre hpre hC h0 h2 (by decide)) fun st3 hpc3 hrsp3 hpost ↦ ?_
  obtain ⟨hz, hout, hSv⟩ := Run.memset_out r h0 h2 hpost
  rw [h1] at hz
  obtain ⟨hF3, hS3, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm2 hwf (by decide +kernel) hC hSv hrsp3
    (a := 976) (n := 136) (N := 0) (by unfold Scratch; omega) (by decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2072)
      (hn : Run.noWriteIn _ o bs.length = true) (hd : o + bs.length ≤ 976 ∨ 1112 ≤ o)
      (h : BytesAt m.dmem (r.off o) bs) ↦
    Run.bytesBC hpre hm2 hwf hC (N := 0) (a := 976) (n := 136) (by decide) hout (by decide) ho hn
      (by omega) h
  have hbuf' := hBC (o := 528) (bs := T) (by omega) (by rw [hT]; decide +kernel)
    (by omega) hbuf
  have hA' := hBC (o := 1144) (bs := List.replicate 200 0) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide +kernel) (by rw [List.length_replicate]; omega) hA
  have h1384' := r.bytesAt_of_call hpre hC (a := 976) (n := 136) (N := 0) (by decide) (by decide)
    hout (o := 664) (bs := wordBytes 58) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 58)
      (fwVal hm2 (o := 664) (n := 8) (v := .lit 58) (by decide) (by decide +kernel)))
  have h120' := hBC (o := 88) (bs := wordBytes (pos + 1).toUInt64)
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]; decide +kernel)
    (by simp [NativeRustc.length_wordBytes]) h120
  have hR2 : r.RegsS st3.data :=
    ⟨⟨RegIs.of_saved_c hSv rfl (regIs_label_c hm2 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm2 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm2 rfl)⟩, RegIs.of_saved_c hSv rfl (regIs_ptrS hm2 rfl),
      RegIs.of_saved_c hSv rfl (regIs_lit_c hm2 rfl), RegIs.of_saved_c hSv rfl (regIs_ptrS hm2 rfl)⟩
  exact pc_at_c (a := r.pcAt b34Offset) (by rw [hpc3]; rfl)
    (seg_b34 hp hc hpre hx hE hpos hT hF3 hS3 h200' hR2 h1384' h120' hbuf' hz hA' cont)

end

end

end NativeRustcX64.WotsLeafProof

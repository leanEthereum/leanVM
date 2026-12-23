module

public import NativeRustcX64.WotsLeaf.ChainStepH

/-!
# A chain's step on x86-64: `PK.seed` and the address absorbed

After the `memset` of the hasher, `b10` copies `PK.seed` to the buffer and counts it, `b13` counts
the position up and spills it, `b16` to `b18` copy the address after `PK.seed` (`seg_b10`);
`b19` follows.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

namespace Run

variable (r : Run) [Labels]

/-- The registers at `b10`: after the `memset` of the hasher. -/
def RegsC (pos : Nat) (m : MachineData) : Prop :=
  r.Funcs m ∧ RegIs m .r13 (BitVec.ofNat 64 pos)

variable {r}

/-- The state at `b10`. -/
theorem match_s10 (hpre : r.Pre) {m : MachineData} {x : List UInt8} (hF : r.Frame m)
    (hS : r.ChainKeep x m) {ret : BitVec 64} (hR : r.Funcs m)
    (h1384 : r.WordAt m 864 (0 : Nat).toUInt64) :
    Match (r.envS m (fun _ ↦ 0) ret) s9 m :=
  match_withLitS (r.match_step hpre hF hS (k := stepRegs)
    ⟨hR.1, hR.2.1, known_ptrS hR.2.2, trivial⟩) rfl (wordAt_lit h1384)

end Run

section
variable [Host] {r : Run}

/-- **`b10` to `b18`**: `PK.seed` buffered, the position counted up and spilled, the address
copied after `PK.seed`; then `b19`. -/
theorem seg_b10 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 40) {i : Nat} {E : List UInt8} (hE : E.length ≤ 800)
    {pos : Nat} (hpos : pos ≤ 14) {A V : List UInt8} (hA : A.length = 22) (hV : V.length = 20)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsC pos m)
    (h1384 : r.WordAt m 864 (0 : Nat).toUInt64)
    (hAd : BytesAt m.dmem (r.off 202) A) (hVc : BytesAt m.dmem (r.off 496) V)
    (hZ : BytesAt m.dmem (r.off 528) (List.replicate 344 0))
    (cont : ∀ m', r.StepIn x i E
      ((keccakF (xorBlock (List.replicate 200 0) (finalBlock (r.seed ++ A ++ V)))).take 20)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b6Offset else r.pcAt b9Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b10Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b19Offset).toBitVec
  have hm := r.match_s10 hpre hF hS.1 hR.1 h1384 (ret := (r.pcAt b19Offset).toBitVec)
  have hseed := Run.seed_at hpre hF
  refine blk_c r hp b10_in_code (List.cons_ne_nil _ _) run_b10 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at_c (a := r.pcAt b13Offset) ((pc_true_c hpc).trans (labelAt_c r hp b13_in_code rfl)) ?_
  refine blk_c r hp b13_in_code (List.cons_ne_nil _ _) (exec_after run_b10 run_b13) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at_c (a := r.pcAt b16Offset) (hpc2.trans (labelAt_c r hp b16_in_code rfl)) ?_
  refine blk_c r hp b16_in_code (List.cons_ne_nil _ _) (exec_after run_b13 run_b16) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at_c (a := r.pcAt b17Offset) (pc_false_c hpc3) ?_
  refine blk_c r hp b17_in_code (List.cons_ne_nil _ _) (exec_after run_b16 run_b17) hwf
    (fun _ h ↦ nomatch h) hm3 fun st4 hm4 hpc4 ↦ ?_
  refine pc_at_c (a := r.pcAt b18Offset) (pc_false_c hpc4) ?_
  refine blk_c r hp b18_in_code (List.cons_ne_nil _ _) (exec_after run_b17 run_b18) hwf
    (fun _ _ ↦ rfl) hm4 fun st5 hm5 hpc5 ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm5 hwf rfl (frameWrites_of_restOK (by native_decide))
  have h0 : Run.RegIs st5.data .rdi (r.off 748) := regIs_ptrS hm5 rfl
  have h1 : Run.RegIs st5.data .rsi (r.off 202) := regIs_ptrS hm5 rfl
  have h2 := toNat_of_lit hm5 (y := .rdx) (c := 22) rfl (by native_decide)
  have hbuf0 : BytesAt st5.data.dmem (r.off 728) r.seed :=
    fwCopy20X hm5 (o := 728) (by native_decide) (k' := 4) (o' := 0) (by native_decide) (by native_decide)
      (by native_decide) (Run.length_seedR r) (bytesAt_add_zero_c hseed)
  have h120w : r.WordAt st5.data 88 (pos + 1).toUInt64 := by
    have := fwVal hm5 (o := 88) (n := 8) (v := .bin .add .W64 (.reg .r13) (.lit 1)) (by native_decide)
      (by native_decide)
    have e : Sym.eval (r.envS m (fun _ ↦ 0) (r.pcAt b19Offset).toBitVec)
        (.bin .add .W64 (.reg .r13) (.lit 1)) = BitVec.ofNat 64 (pos + 1) := by
      show BinOp.apply .add .W64 (m.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      rw [show m.regs.get64 .r13 = BitVec.ofNat 64 pos from hR.2]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]
    rw [e] at this
    exact wordAt_of_lit this
  refine call_then hpc5 hc.1 (r.memcpy_pre hpre hC h0 h1 h2 (by native_decide) (by native_decide) (by native_decide))
    fun st6 hpc6 hrsp6 hpost ↦ ?_
  obtain ⟨hcp, hout, hSv⟩ := Run.memcpy_out r h0 h1 h2 hpost
  have hAd1 : BytesAt st5.data.dmem (r.off 202) A :=
    r.bytesAt_keptS hpre hm5 hwf (by omega) hAd (by rw [hA]; native_decide)
  rw [bytesOf_of_bytesAt' hAd1 hA] at hcp
  obtain ⟨hF6, hS6, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm5 hwf (by native_decide) hC hSv hrsp6
    (a := 748) (n := 22) (N := 0) (by unfold Scratch; omega) (by native_decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2408)
      (hn : Run.noWriteIn _ o bs.length = true) (hd : o + bs.length ≤ 748 ∨ 770 ≤ o)
      (h : BytesAt m.dmem (r.off o) bs) ↦
    Run.bytesBC hpre hm5 hwf hC (N := 0) (a := 748) (n := 22) (by native_decide) hout (by native_decide) ho hn
      (by omega) h
  have hbuf' : BytesAt st6.data.dmem (r.off 728) (r.seed ++ A) :=
    BytesAt.cat_c (r.bytesAt_of_call hpre hC (a := 748) (n := 22) (N := 0) (by native_decide) (by native_decide)
      hout (o := 728) (by rw [Run.length_seedR]; omega) (by rw [Run.length_seedR]; omega) hbuf0) hcp
      (by rw [Run.length_seedR])
  have h1384' := r.bytesAt_of_call hpre hC (a := 748) (n := 22) (N := 0) (by native_decide) (by native_decide)
    hout (o := 864) (bs := wordBytes 20) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 20)
      (fwVal hm5 (o := 864) (n := 8) (v := .lit 20) (by native_decide) (by native_decide)))
  have h120' := r.bytesAt_of_call hpre hC (a := 748) (n := 22) (N := 0) (by native_decide) (by native_decide)
    hout (o := 88) (bs := wordBytes (pos + 1).toUInt64) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) h120w
  have hV' := hBC (o := 496) (bs := V) (by omega) (by rw [hV]; native_decide) (by omega) hVc
  have hZ' : BytesAt st6.data.dmem (r.off 528) (List.replicate 200 0) := by
    have hz : BytesAt m.dmem (r.off 528) (List.replicate 200 0) := by
      have e : (List.replicate 344 (0 : UInt8)).take 200 = List.replicate 200 0 := by
        rw [List.take_replicate]
        rfl
      have := take_of_bytesAt_c hZ 200
      rwa [e] at this
    exact hBC (o := 528) (bs := List.replicate 200 0) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; native_decide) (by rw [List.length_replicate]; omega) hz
  have hR2 : r.RegsB st6.data :=
    ⟨RegIs.of_saved_c hSv rfl (regIs_lit_c hm5 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm5 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm5 rfl), RegIs.of_saved_c hSv rfl (regIs_lit_c hm5 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm5 rfl)⟩
  exact pc_at_c (a := r.pcAt b19Offset) (by rw [hpc6]; rfl)
    (seg_b19 hp hc hpre hx hE hpos (Run.length_seedR r) hA hV hF6 hS6 h200' hR2 h1384' h120' hbuf' hV'
      hZ' cont)

end

end

end NativeRustcX64.WotsLeafProof

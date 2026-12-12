module

public import NativeRustcX64.WotsLeaf.ChainStepG

/-!
# A chain's step on x86-64: the value absorbed

After the address's `memcpy`, `b18`, `b14`, `b22`, `b24` and `b25` count the buffer to 40 bytes and
`b26` copies the value after them (`seg_b18`); `b27` follows.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

namespace Run

variable (r : Run) [Labels]

/-- The registers at `b18`: after the address's copy. -/
def RegsB (m : MachineData) : Prop :=
  RegIs m .rbx (BitVec.ofNat 64 22) ∧ RegIs m .r12 (Labels.label "memcpy").toBitVec ∧
    RegIs m .r14 (r.off 528) ∧ RegIs m .r13 (BitVec.ofNat 64 22) ∧ RegIs m .rbp (r.off 202)

variable {r}

/-- The state at `b18`. -/
theorem match_s19 (hpre : r.Pre) {m : MachineData} {x : List UInt8} (hF : r.Frame m)
    (hS : r.ChainKeep x m) {ret : BitVec 64} (hR : r.RegsB m) (h1384 : r.WordAt m 664 18) :
    Match (r.envS m (fun _ ↦ 0) ret) s18 m :=
  match_withLitS (r.match_step hpre hF hS (k := [(.rbx, .lit 22), (.r12, .label "memcpy"),
    (.r14, .ptr 0 528), (.r13, .lit 22), (.rbp, .ptr 0 202)])
    ⟨known_lit hR.1, hR.2.1, known_ptrS hR.2.2.1, known_lit hR.2.2.2.1, known_ptrS hR.2.2.2.2,
      trivial⟩) rfl (wordAt_lit h1384)

end Run

section
variable [Host] {r : Run}

/-- **`b18` to `b26`**: the buffer counted to 40, the value copied after the address; then `b27`. -/
theorem seg_b18 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {pos : Nat} (hpos : pos ≤ 14) {S0 A V : List UInt8} (hS0 : S0.length = 18)
    (hA : A.length = 22) (hV : V.length = 18)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsB m)
    (h1384 : r.WordAt m 664 18) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hbuf : BytesAt m.dmem (r.off 528) (S0 ++ A)) (hVc : BytesAt m.dmem (r.off 1112) V)
    (hZ : BytesAt m.dmem (r.off 328) (List.replicate 200 0))
    (cont : ∀ m', r.StepIn x i E
      ((keccakF (xorBlock (List.replicate 200 0) (finalBlock (S0 ++ A ++ V)))).take 18)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b18Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b27Offset).toBitVec
  have hm := r.match_s19 hpre hF hS.1 hR h1384 (ret := (r.pcAt b27Offset).toBitVec)
  refine blk_c r hp b18_in_code (List.cons_ne_nil _ _) run_b18 hwf (fun _ h ↦ nomatch h) hm
    fun st hm1 hpc ↦ ?_
  refine pc_at_c (a := r.pcAt b14Offset) ((pc_true_c hpc).trans (labelAt_c r hp b14_in_code rfl)) ?_
  refine blk_c r hp b14_in_code (List.cons_ne_nil _ _) (exec_after run_b18 run_b14) hwf
    (fun _ h ↦ nomatch h) hm1 fun st2 hm2 hpc2 ↦ ?_
  refine pc_at_c (a := r.pcAt b22Offset) ((pc_true_c hpc2).trans (labelAt_c r hp b22_in_code rfl)) ?_
  refine blk_c r hp b22_in_code (List.cons_ne_nil _ _) (exec_after run_b14 run_b22) hwf
    (fun _ h ↦ nomatch h) hm2 fun st3 hm3 hpc3 ↦ ?_
  refine pc_at_c (a := r.pcAt b24Offset) (hpc3.trans (labelAt_c r hp b24_in_code rfl)) ?_
  refine blk_c r hp b24_in_code (List.cons_ne_nil _ _) (exec_after run_b22 run_b24) hwf
    (fun _ h ↦ nomatch h) hm3 fun st4 hm4 hpc4 ↦ ?_
  refine pc_at_c (a := r.pcAt b25Offset) (pc_false_c hpc4) ?_
  refine blk_c r hp b25_in_code (List.cons_ne_nil _ _) (exec_after run_b24 run_b25) hwf
    (fun _ h ↦ nomatch h) hm4 fun st5 hm5 hpc5 ↦ ?_
  refine pc_at_c (a := r.pcAt b26Offset) (pc_false_c hpc5) ?_
  refine blk_c r hp b26_in_code (List.cons_ne_nil _ _) (exec_after run_b25 run_b26) hwf
    (fun _ _ ↦ rfl) hm5 fun st6 hm6 hpc6 ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm6 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have h0 : Run.RegIs st6.data .rdi (r.off 568) := regIs_ptrS hm6 rfl
  have h1 : Run.RegIs st6.data .rsi (r.off 1112) := regIs_ptrS hm6 rfl
  have h2 := toNat_of_lit hm6 (y := .rdx) (c := 18) rfl (by decide)
  refine call_then hpc6 hc.1 (r.memcpy_pre hpre hC h0 h1 h2 (by decide) (by decide) (by decide))
    fun st7 hpc7 hrsp7 hpost ↦ ?_
  obtain ⟨hcp, hout, hSv⟩ := Run.memcpy_out r h0 h1 h2 hpost
  have hV1 : BytesAt st6.data.dmem (r.off 1112) V :=
    r.bytesAt_keptS hpre hm6 hwf (by omega) hVc (by rw [hV]; decide +kernel)
  rw [bytesOf_of_bytesAt' hV1 hV] at hcp
  obtain ⟨hF7, hS7, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm6 hwf (by decide +kernel) hC hSv hrsp7
    (a := 568) (n := 18) (N := 0) (by unfold Scratch; omega) (by decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2072)
      (hn : Run.noWriteIn _ o bs.length = true) (hd : o + bs.length ≤ 568 ∨ 586 ≤ o)
      (h : BytesAt m.dmem (r.off o) bs) ↦
    Run.bytesBC hpre hm6 hwf hC (N := 0) (a := 568) (n := 18) (by decide) hout (by decide) ho hn
      (by omega) h
  have hbuf' : BytesAt st7.data.dmem (r.off 528) (S0 ++ A ++ V) :=
    BytesAt.cat_c (hBC (o := 528) (bs := S0 ++ A) (by simp [hS0, hA]) (by simp [hS0, hA]; decide +kernel)
      (by simp [hS0, hA]) hbuf) hcp (by simp [hS0, hA])
  have h1384' := r.bytesAt_of_call hpre hC (a := 568) (n := 18) (N := 0) (by decide) (by decide)
    hout (o := 664) (bs := wordBytes 40) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 40)
      (fwVal hm6 (o := 664) (n := 8) (v := .lit 40) (by decide) (by decide +kernel)))
  have h120' := hBC (o := 88) (bs := wordBytes (pos + 1).toUInt64)
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]; decide +kernel)
    (by simp [NativeRustc.length_wordBytes]) h120
  have hZ' := hBC (o := 328) (bs := List.replicate 200 0) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide +kernel) (by rw [List.length_replicate]; omega) hZ
  have hR2 : r.RegsA st7.data :=
    ⟨RegIs.of_saved_c hSv rfl (regIs_lit_c hm6 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm6 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm6 rfl), RegIs.of_saved_c hSv rfl (regIs_lit_c hm6 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm6 rfl)⟩
  exact pc_at_c (a := r.pcAt b27Offset) (by rw [hpc7]; rfl)
    (seg_b27 hp hc hpre hx hE hpos (by simp [hS0, hA, hV]) hF7 hS7 h200' hR2 h1384' h120' hbuf' hZ'
      cont)

end

end

end NativeRustcX64.WotsLeafProof

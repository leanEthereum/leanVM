module

public import NativeRustcX64.WotsLeaf.ChainStepD
public import NativeRustcX64.InlineTh.Final
public import NativeRustcX64.InlineTh.Model

/-!
# A chain's step on x86-64: the permutation

`b35` XORs the padded block into the state (`xorFinal`) and calls `keccak_f`; `b36` follows.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

@[expose] public section

theorem bytesOf_of_bytesAt' {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (h : BytesAt d a bs) (hn : bs.length = n) : bytesOf d a n = bs := by
  subst hn
  exact bytesOf_of_bytesAt h

theorem length_xorBlock (a b : List UInt8) : (xorBlock a b).length = 200 :=
  length_stateBytes _

theorem length_keccakF (a : List UInt8) : (keccakF a).length = 200 :=
  length_stateBytes _

section
variable [Host] {r : Run}

/-- **`b35`**: the block `T` (58 bytes, then zeros) XORed into the zero state, `keccak_f`; then
`b36`. -/
theorem seg_b35 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {pos : Nat} (hpos : pos ≤ 14) {T : List UInt8} (hT : T.length = 58)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsS m)
    (h1384 : r.WordAt m 664 58) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hB : BytesAt m.dmem (r.off 976) (T ++ List.replicate 78 0))
    (hA : BytesAt m.dmem (r.off 1144) (List.replicate 200 0))
    (cont : ∀ m', r.StepIn x i E ((keccakF (xorBlock (List.replicate 200 0) (finalBlock T))).take 18)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b35Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b36Offset).toBitVec
  have hm := r.match_s36 hpre hF hS.1 hR h1384 (ret := (r.pcAt b36Offset).toBitVec)
  refine blk_c r hp b35_in_code (List.cons_ne_nil _ _) run_b35 hwf (fun _ _ ↦ rfl) hm
    fun st hm1 hpc ↦ ?_
  have hK1 := Run.KeepsRange.of_blockS hpre hm1 hwf (by decide +kernel)
  have hC := Run.AtCall.of_matchS r hpre hF hm1 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have hfin := NativeRustcX64.InlineTh.xorFinal hm1 hwf (r := 0) (b := r.base) (sz := frameRegion)
    rfl (oA := 1144) (oK := 976) (L := 58) (by decide) (by decide +kernel) (T := T) hT (by decide) hB
  have hbo : bytesOf m.dmem (r.off 1144) 200 = List.replicate 200 0 := by
    have := bytesOf_of_bytesAt hA
    rwa [List.length_replicate] at this
  have hfin' : BytesAt st.data.dmem (r.off 1144) (xorBlock (List.replicate 200 0) (finalBlock T)) := by
    have h := hfin
    rw [show Sym.Env.mem0 (r.envS m (fun _ ↦ 0) (r.pcAt b36Offset).toBitVec) = m.dmem from rfl] at h
    rw [show r.base + BitVec.ofNat 64 1144 = r.off 1144 from rfl, hbo] at h
    exact h
  have h0 : Run.RegIs st.data .rdi (r.off 1144) := regIs_ptrS hm1 rfl
  have hY : bytesOf st.data.dmem (r.off 1144) 200 = xorBlock (List.replicate 200 0) (finalBlock T) := by
    have := bytesOf_of_bytesAt hfin'
    rwa [length_xorBlock] at this
  refine call_then hpc hc.2.2.2.2.1 (r.keccakF_pre hpre hC h0 (by decide)) fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hY2, hout, hSv⟩ := Run.keccakF_out r h0 hpost
  rw [hY] at hY2
  have hS2 := (hS.of_keeps hx hE hK1).of_keeps hx hE
    (Run.KeepsRange.of_call hpre hC (a := 1144) (n := 200) (by unfold Scratch; omega) (by decide) hout)
  have hF2 := r.frame_of_call hpre hC hSv hrsp2 (a := 1144) (n := 200) (by decide) (by decide) hout
  have kept := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2072)
      (hd : o + bs.length ≤ 1144 ∨ 1344 ≤ o) (h : BytesAt st.data.dmem (r.off o) bs) ↦
    r.bytesAt_of_call hpre hC (a := 1144) (n := 200) (by decide) (by decide) hout ho (by omega) h
  have h200' := r.bytesAt_of_call hpre hC (a := 1144) (n := 200) (N := keccakFStack) (by decide)
    (by decide) hout (o := 168) (bs := be32 i.toUInt32) (by simp [length_be32_c])
    (by simp [length_be32_c]) (r.bytesAt_keptS hpre hm1 hwf (by simp [length_be32_c]) h200
      (by simp [length_be32_c]; decide +kernel))
  have h1384' := kept (o := 664) (bs := wordBytes 58) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 58)
      (fwVal hm1 (o := 664) (n := 8) (v := .lit 58) (by decide) (by decide +kernel)))
  have h120' := kept (o := 88) (bs := wordBytes (pos + 1).toUInt64)
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes])
    (r.bytesAt_keptS hpre hm1 hwf (by simp [NativeRustc.length_wordBytes]) h120
      (by simp [NativeRustc.length_wordBytes]; decide +kernel))
  have hR2 : r.RegsS st2.data :=
    ⟨⟨RegIs.of_saved_c hSv rfl (regIs_label_c hm1 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm1 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl)⟩, RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl),
      RegIs.of_saved_c hSv rfl (regIs_lit_c hm1 rfl), RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl)⟩
  exact pc_at_c (a := r.pcAt b36Offset) (by rw [hpc2]; rfl)
    (seg_b36 hp hpre hx hE hpos (Y := keccakF (xorBlock (List.replicate 200 0) (finalBlock T)))
      (length_keccakF _) hF2 hS2 h200' hR2 h1384' h120' hY2 cont)

/-- **`b34`**: the buffer's 58 bytes copied to the block; then `b35`. -/
theorem seg_b34 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x : List UInt8} (hx : x.length = 36) {i : Nat} {E : List UInt8} (hE : E.length ≤ 648)
    {pos : Nat} (hpos : pos ≤ 14) {T : List UInt8} (hT : T.length = 58)
    {R : MachineState → Prop} {m : MachineData} (hF : r.Frame m) (hS : r.SKeep x i E m)
    (h200 : BytesAt m.dmem (r.off 168) (be32 i.toUInt32)) (hR : r.RegsS m)
    (h1384 : r.WordAt m 664 58) (h120 : r.WordAt m 88 (pos + 1).toUInt64)
    (hbuf : BytesAt m.dmem (r.off 528) T) (hZ : BytesAt m.dmem (r.off 976) (List.replicate 136 0))
    (hA : BytesAt m.dmem (r.off 1144) (List.replicate 200 0))
    (cont : ∀ m', r.StepIn x i E ((keccakF (xorBlock (List.replicate 200 0) (finalBlock T))).take 18)
      (pos + 1) m' →
      Eventually (step1 Host.exe) R ⟨m', if pos + 1 = 15 then r.pcAt b5Offset else r.pcAt b8Offset⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt b34Offset⟩ := by
  have hwf := r.frame_wfS hpre hF.2.2.2 (fun _ ↦ 0) (r.pcAt b35Offset).toBitVec
  have hm := r.match_s36 hpre hF hS.1 hR h1384 (ret := (r.pcAt b35Offset).toBitVec)
  refine blk_c r hp b34_in_code (List.cons_ne_nil _ _) run_b34 hwf (fun _ _ ↦ rfl) hm
    fun st hm1 hpc ↦ ?_
  have hC := Run.AtCall.of_matchS r hpre hF hm1 hwf rfl (frameWrites_of_restOK (by decide +kernel))
  have h0 : Run.RegIs st.data .rdi (r.off 976) := regIs_ptrS hm1 rfl
  have h1 : Run.RegIs st.data .rsi (r.off 528) := regIs_ptrS hm1 rfl
  have h2 := toNat_of_lit hm1 (y := .rdx) (c := 58) rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hC h0 h1 h2 (by decide) (by decide) (by decide))
    fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hcp, hout, hSv⟩ := Run.memcpy_out r h0 h1 h2 hpost
  have hbuf1 : BytesAt st.data.dmem (r.off 528) T :=
    r.bytesAt_keptS hpre hm1 hwf (by omega) hbuf (by rw [hT]; decide +kernel)
  rw [bytesOf_of_bytesAt' hbuf1 hT] at hcp
  obtain ⟨hF2, hS2, h200'⟩ := Run.keepBC hpre hx hE hS h200 hm1 hwf (by decide +kernel) hC hSv hrsp2
    (a := 976) (n := 58) (N := 0) (by unfold Scratch; omega) (by decide) hout
  have hBC := fun {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2072)
      (hn : Run.noWriteIn _ o bs.length = true) (hd : o + bs.length ≤ 976 ∨ 1034 ≤ o)
      (h : BytesAt m.dmem (r.off o) bs) ↦
    Run.bytesBC hpre hm1 hwf hC (N := 0) (a := 976) (n := 58) (by decide) hout (by decide) ho hn
      (by omega) h
  have hz78 : BytesAt m.dmem (r.off 1034) (List.replicate 78 0) := by
    have e : ((List.replicate 136 (0 : UInt8)).drop 58).take 78 = List.replicate 78 0 := by
      rw [List.drop_replicate, List.take_replicate]
      rfl
    have := BytesAt.slice_c hZ 58 78
    rw [Run.off_add, e] at this
    exact this
  have hz78 : BytesAt m.dmem (r.off 1034) (List.replicate 78 0) := by
    have e : ((List.replicate 136 (0 : UInt8)).drop 58).take 78 = List.replicate 78 0 := by
      rw [List.drop_replicate, List.take_replicate]
      rfl
    have := BytesAt.slice_c hZ 58 78
    rw [Run.off_add, e] at this
    exact this
  have hZ' : BytesAt st2.data.dmem (r.off 1034) (List.replicate 78 0) :=
    hBC (o := 1034) (bs := List.replicate 78 0) (by rw [List.length_replicate]; omega)
      (by rw [List.length_replicate]; decide +kernel) (by rw [List.length_replicate]; omega) hz78
  have hB : BytesAt st2.data.dmem (r.off 976) (T ++ List.replicate 78 0) :=
    BytesAt.cat_c hcp hZ' (by rw [hT])
  have hA' := hBC (o := 1144) (bs := List.replicate 200 0) (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate]; decide +kernel) (by rw [List.length_replicate]; omega) hA
  have h1384' := r.bytesAt_of_call hpre hC (a := 976) (n := 58) (N := 0) (by decide) (by decide)
    hout (o := 664) (bs := wordBytes 58) (by simp [NativeRustc.length_wordBytes])
    (by simp [NativeRustc.length_wordBytes]) (wordAt_of_lit (r := r) (c := 58)
      (fwVal hm1 (o := 664) (n := 8) (v := .lit 58) (by decide) (by decide +kernel)))
  have h120' := hBC (o := 88) (bs := wordBytes (pos + 1).toUInt64)
    (by simp [NativeRustc.length_wordBytes]) (by simp [NativeRustc.length_wordBytes]; decide +kernel)
    (by simp [NativeRustc.length_wordBytes]) h120
  have hR2 : r.RegsS st2.data :=
    ⟨⟨RegIs.of_saved_c hSv rfl (regIs_label_c hm1 rfl), RegIs.of_saved_c hSv rfl (regIs_label_c hm1 rfl),
      RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl)⟩, RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl),
      RegIs.of_saved_c hSv rfl (regIs_lit_c hm1 rfl), RegIs.of_saved_c hSv rfl (regIs_ptrS hm1 rfl)⟩
  exact pc_at_c (a := r.pcAt b35Offset) (by rw [hpc2]; rfl)
    (seg_b35 hp hc hpre hx hE hpos hT hF2 hS2 h200' hR2 h1384' h120' hB hA' cont)

end

end

end NativeRustcX64.WotsLeafProof

module

public import NativeRustcX64.SphincsVerify.Digest.Exec
public import NativeRustcX64.SphincsVerify.Digest.Ext
public import NativeRustcX64.SphincsVerify.Digest.Copy
public import NativeRustcX64.SphincsVerify.Spec

/-!
# `H_msg`'s input is built and copied (x86-64)

`b34` writes the 132 bytes `R | PK.seed | PK.root | FRAME | M` at `3272`: `R` from the raw
signature, the key from the frame, `FRAME` as immediates, `M` through the pointer at `8`
(`digestInput`). It calls `memcpy(10112, 3272, 132)`: at `b35` the input is at `10112` (`Built`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- What `H_msg` hashes: `R | PK.seed | PK.root | FRAME | M`. -/
def hIn (r : Run) : List UInt8 := digestInput r.sig.randomizer r.seed r.pk.root r.msgB

/-- **At `b35`**: what the digest keeps, `R14` the copy's address, the input there. -/
def Built (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ Run.RegIs m .r14 (r.off 10112) ∧ BytesAt m.dmem (r.off 10112) (hIn r)

end

public section

theorem length_hIn (r : Run) : (hIn r).length = 132 := by
  simp [hIn, digestInput, frame, context, Run.sig, Signature.fromBytes, slice, Run.seed, Run.pk,
    PublicKey.fromBytes, r.hpk, r.hmsg, r.hsig]

/-- `FRAME`'s bytes are the immediates `b34` stores. -/
theorem frame_eq : frame =
    (List.range 8).map (byteOf (BitVec.ofNat 64 5788091310693689344)) ++
    (List.range 8).map (byteOf (BitVec.ofNat 64 3561848484582541640)) ++
    (List.range 8).map (byteOf (BitVec.ofNat 64 3543831727953164856)) ++
    (List.range 8).map (byteOf (BitVec.ofNat 64 3472663681671313968)) ++
    (List.range 8).map (byteOf (BitVec.ofNat 64 3554521219689903930)) ++
    (List.range 2).map (byteOf (BitVec.ofNat 64 12852)) := by
  decide

/-- A slice of bytes in memory. -/
theorem bytesAt_slice {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {k n : Nat} (hk : k + n ≤ bs.length) : BytesAt d (a + BitVec.ofNat 64 k) (slice bs k n) := by
  intro i hi
  have hl : (slice bs k n).length = n := by simp [slice]; omega
  rw [addr_add, h (k + i) (by omega)]
  simp [slice]


/-- **A register `b34` sets to the frame's byte `o`.** -/
theorem regIs_ptr_ext {r : Run} [Labels] {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envExt r m ret) S m') {y : Reg64} {o : Nat} (h : S.reg y = some (.ptr 0 o)) :
    Run.RegIs m' y (r.off o) :=
  hm.regs y _ h

/-- Bytes at the start of bytes in memory. -/
theorem bytesAt_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat) :
    BytesAt d a (bs.take n) := fun i hi ↦ by
  rw [List.getElem_take]
  exact h i (by simp at hi; omega)

/-- Bytes after the start of bytes in memory. -/
theorem bytesAt_drop {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (k : Nat) :
    BytesAt d (a + BitVec.ofNat 64 k) (bs.drop k) := fun i hi ↦ by
  rw [List.getElem_drop, addr_add]
  simp at hi
  exact h (k + i) (by omega)

variable [Host]

/-- **`R | PK.seed | PK.root | FRAME | M` is written at `3272`** by `b34`. -/
theorem input_written (r : Run) (hpre : r.Pre) {m m₁ : MachineData} {ret : BitVec 64}
    {S' : SState} {x : Exit} (hx : exec b34 s34 = some (S', x))
    (hF : r.Frame m) (hI : r.Inputs m) (hm : Match (envExt r m ret) S' m₁) :
    BytesAt m₁.dmem (r.off 3272) (hIn r) := by
  rw [run_b34] at hx
  obtain ⟨h1, -⟩ := Prod.mk.inj (Option.some.inj hx)
  subst h1
  have hRl : r.sig.randomizer.length = 18 := by simp [Run.sig, Signature.fromBytes, slice, r.hsig]
  have hsl : r.seed.length = 18 := by simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]
  have hrl : r.pk.root.length = 18 := by simp [Run.pk, PublicKey.fromBytes, r.hpk]
  have hfl : frame.length = 42 := by simp [frame, context]
  have hRsrc : BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 0) r.sig.randomizer :=
    bytesAt_slice (r.sig_at hpre hF.2.2.1) (k := 0) (n := 18) (by rw [r.hsig]; omega)
  have hseed : BytesAt m₁.dmem (r.off 3290) r.seed :=
    copy hm (r := 0) (o := 3290) (r' := 0) (o' := 16) (n := 18) rfl (by decide) (by decide) hsl
      (by rw [envExt_base0]; exact bytesAt_take hI.1 18)
  have hroot : BytesAt m₁.dmem (r.off 3308) r.pk.root :=
    copy hm (r := 0) (o := 3308) (r' := 0) (o' := 34) (n := 18) rfl (by decide) (by decide) hrl
      (by rw [envExt_base0]; have := bytesAt_drop hI.1 18; rw [Run.off_add] at this; exact this)
  have hR : BytesAt m₁.dmem (r.off 3272) r.sig.randomizer :=
    copy hm (r := 0) (o := 3272) (r' := 4) (o' := 0) (n := 18) rfl (by decide) (by decide) hRl hRsrc
  have hmsg : BytesAt m₁.dmem (r.off 3368) r.msgB :=
    copy hm (r := 0) (o := 3368) (r' := 5) (o' := 0) (n := 36) rfl (by decide) (by decide) r.hmsg
      (by rw [envExt_base5]; simpa using r.msg_at hpre hF.2.2.1)
  have f1 : BytesAt m₁.dmem (r.off 3326) ((List.range 8).map
      (byteOf (BitVec.ofNat 64 5788091310693689344))) :=
    hm.bytesAt_write (r := 0) (o := 3326) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .lit 5788091310693689344) (by decide)
  have f2 : BytesAt m₁.dmem (r.off 3334) ((List.range 8).map
      (byteOf (BitVec.ofNat 64 3561848484582541640))) :=
    hm.bytesAt_write (r := 0) (o := 3334) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .lit 3561848484582541640) (by decide)
  have f3 : BytesAt m₁.dmem (r.off 3342) ((List.range 8).map
      (byteOf (BitVec.ofNat 64 3543831727953164856))) :=
    hm.bytesAt_write (r := 0) (o := 3342) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .lit 3543831727953164856) (by decide)
  have f4 : BytesAt m₁.dmem (r.off 3350) ((List.range 8).map
      (byteOf (BitVec.ofNat 64 3472663681671313968))) :=
    hm.bytesAt_write (r := 0) (o := 3350) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .lit 3472663681671313968) (by decide)
  have f5 : BytesAt m₁.dmem (r.off 3358) ((List.range 8).map
      (byteOf (BitVec.ofNat 64 3554521219689903930))) :=
    hm.bytesAt_write (r := 0) (o := 3358) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .lit 3554521219689903930) (by decide)
  have f6 : BytesAt m₁.dmem (r.off 3366) ((List.range 2).map
      (byteOf (BitVec.ofNat 64 12852))) :=
    hm.bytesAt_write (r := 0) (o := 3366) (n := 2) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := .lit 12852) (by decide)
  have hframe : BytesAt m₁.dmem (r.off 3326) frame := by
    rw [frame_eq]
    have l8 : ∀ v : BitVec 64, ((List.range 8).map (byteOf v)).length = 8 := fun v ↦ by simp
    have g1 := bytesAt_cat (k := 8) f1 (l8 _) rfl f2
    have g2 := bytesAt_cat (k := 16) g1 (by simp only [List.length_append, l8]) rfl f3
    have g3 := bytesAt_cat (k := 24) g2 (by simp only [List.length_append, l8]) rfl f4
    have g4 := bytesAt_cat (k := 32) g3 (by simp only [List.length_append, l8]) rfl f5
    exact bytesAt_cat (k := 40) g4 (by simp only [List.length_append, l8]) rfl f6
  have h1 := bytesAt_cat (k := 18) hR hRl rfl hseed
  have h2 := bytesAt_cat (k := 36) h1 (by simp [hRl, hsl]) rfl hroot
  have h3 := bytesAt_cat (k := 54) h2 (by simp [hRl, hsl, hrl]) rfl hframe
  exact bytesAt_cat (k := 96) h3 (by simp [hRl, hsl, hrl, hfl]) rfl hmsg

/-- **`H_msg`'s input is copied** (`b34`, then `memcpy`): `b35`. -/
theorem build_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hA : r.AtHMsg m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b35Offset ∧ Built r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b34Offset⟩ := by
  obtain ⟨hF, hI, h15, h14, hw⟩ := hA
  have hwf := wfExt r hpre hF.2.2.2 hF.2.2.1 (r.pc Sphincs.SphincsVerify.b35Offset).toBitVec
  have hk' := Sphincs.SphincsVerify.b34_in_code.trans hp.1 (by decide)
  have hj : Sphincs.SphincsVerify.b34Offset + Sphincs.SphincsVerify.b34.length =
      Sphincs.SphincsVerify.b35Offset := by decide
  refine exec_then_ro hk' run_b34 hwf
    (fun _ _ ↦ by show (r.pc Sphincs.SphincsVerify.b35Offset).toBitVec = _; rw [Run.pc, ← hj, Nat.add_assoc])
    (match_ext r hpre hF h14 h15 hw _) fun st hm₁ hpc ↦ ?_
  have hc₁ := atCall_of_ext r hpre hF hm₁ hwf rfl (by decide)
  have hI₁ := inputs_of_ext r hpre hm₁ hwf (by decide) hI
  have hsrc := input_written r hpre run_b34 hF hI hm₁
  have r0 : Run.RegIs st.data .rdi (r.off 10112) := regIs_ptr_ext hm₁ (y := .rdi) (o := 10112) rfl
  have r1 : Run.RegIs st.data .rsi (r.off 3272) := regIs_ptr_ext hm₁ (y := .rsi) (o := 3272) rfl
  have r2 : (reg st.data .rdx).toNat = 132 := rdx_lit hm₁ (c := 132) rfl (by decide)
  refine call_then hpc hc.1 (r.memcpy_pre hpre hc₁ r0 r1 r2 (by decide) (by decide) (by decide))
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  rw [Nat.add_assoc, hj]
  rw [← length_hIn r, bytesOf_of_bytesAt hsrc] at hB
  exact .done _ ⟨rfl, Keep.of_call hpre hc₁ hI₁ hS hsp₂ (by unfold Scratch; omega) (by decide) hout,
    regIs_of_saved hS rfl (regIs_ptr_ext hm₁ (y := .r14) (o := 10112) rfl), hB⟩

end

end NativeRustcX64.SphincsVerifyProof.Digest

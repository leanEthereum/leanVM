module

public import NativeRustcArm.SphincsVerify.Digest.Copy
public import NativeRustcArm.SphincsVerify.Digest.Exec
public import NativeRustcArm.Rodata.Names
public import NativeRustcArm.Hasher.Bytes
public import NativeRustc.HashBytes

/-!
# The digest's input and `H_msg`: `b28`

`b28` builds `R | PK.seed | PK.root | FRAME | M` (120 bytes, `digestInput`) at `7520`, copies it
to `16064` and calls `keccak256::hash` on the copy: `H_msg` at `14464`. `b28A` reads `FRAME`
(rodata) and the message's address (`[sp + 72]`), `b28B` the message: the two read regions are
never in one environment. `FRAME`'s last four bytes are a literal of the code (`frameTail`), and
the copy reads `FRAME`'s bytes `12 .. 20` as one word assembled from the bytes `b28A` stored and
that literal (`tailV`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- The digest input. -/
def _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput (r : Run) : List UInt8 := digestInput r.sig.randomizer r.seed r.pk.root r.msg

/-- The word of `FRAME`'s bytes `12 .. 20` the copy stores: the four bytes `b28A` stored, then the
literal. -/
def tailV : Sym :=
  .bin .add .W64 (.load 0 7592 1) (.un (.shift .LSL 8) .W64 (.bin .add .W64 (.load 0 7593 1)
    (.un (.shift .LSL 8) .W64 (.bin .add .W64 (.load 0 7594 1) (.un (.shift .LSL 8) .W64
      (.bin .add .W64 (.load 0 7595 1) (.lit 212436070400)))))))

end

public section

section
variable {r : Run} [Labels]

omit [Labels] in
theorem bytesAt_cat {d : DataMem} {a b : Nat} {xs ys : List UInt8} (h1 : BytesAt d (r.off a) xs)
    (h2 : BytesAt d (r.off b) ys) (hb : a + xs.length = b) : BytesAt d (r.off a) (xs ++ ys) :=
  bytesAt_append h1 (by rw [Run.off_add, hb]; exact h2)

omit [Labels] in
theorem Run.length_seed : r.seed.length = 20 := by
  simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]

omit [Labels] in
theorem Run.length_root : r.pk.root.length = 20 := by
  simp [Run.pk, PublicKey.fromBytes, r.hpk]

omit [Labels] in
theorem length_frame : frame.length = 20 := by decide

omit [Labels] in
theorem Run.seed_root : r.seed ++ r.pk.root = r.pkBytes := by
  simp only [Run.seed, Run.pk, PublicKey.fromBytes, List.take_append_drop]

end

/-- **`FRAME`'s bytes `12 .. 20` as the copy stores them**: the bytes `12 .. 16` loaded, then the
literal. -/
theorem tailV_bytes [Labels] (env : Env)
    (h : ∀ i < 4, env.load 0 (7592 + i) 1 = BitVec.ofNat 64 (frame.getD (12 + i) 0).toNat) :
    (List.range 8).map (byteOf (tailV.eval env)) = (frame.drop 12).take 8 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero] at h0 h1 h2 h3
  simp only [tailV, Sym.eval]
  rw [h0, h1, h2, h3]
  decide

variable [NativeRustcArm.Host]

/-- **After `b28A`**: what the digest keeps, the words and registers the later blocks read, the
input's first 76 bytes at `7520`, the message's address in X12, `FRAME`'s last 4 bytes in X8,
the call's arguments. -/
@[expose] def BuiltA (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X23 (r.off 14464) ∧ Run.RegIs m .X24 (r.off 16064) ∧
    r.WordAt m 48 (r.addr 740) ∧ Run.RegIs m .X22 (r.off 7520) ∧ Run.RegIs m .X12 r.msgPtr ∧
    Run.RegIs m .X8 (BitVec.ofNat 64 frameTail) ∧ Run.RegIs m .X0 (r.off 14464) ∧
    Run.RegIs m .X1 (r.off 16064) ∧ Run.RegIs m .X2 (BitVec.ofNat 64 120) ∧
    BytesAt m.dmem (r.off 7520) (r.sig.randomizer ++ r.pkBytes ++ frame.take 16)

/-- **`b28A`**: `R`, `PK.seed`, `PK.root` and `FRAME`'s first 16 bytes into the input. -/
theorem build_a (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hA : r.AtDigest m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc (Sphincs.SphincsVerify.b28Offset + 31) ∧ BuiltA r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b28Offset⟩ := by
  obtain ⟨hF, hI, h72, h48, h22, h23, h24⟩ := hA
  have hK : KeepD r m := ⟨hF, hI⟩
  have hfd := r.frameData hpre hF
  have hmap : Mapped m.dmem (Labels.label frameLabel).toBitVec 20 := by
    have := mapped_of_bytesAt hfd
    rwa [length_frame] at this
  have hnw : NoWrap (Labels.label frameLabel).toBitVec 20 := hpre.2.2.2.1
  have hap : Apart (Labels.label frameLabel).toBitVec 20 (stackBelow r.m0 sphincsStack) sphincsStack :=
    hpre.2.2.2.2.1
  have hwf := Run.wf_frame_ext r hpre hF hmap hnw hap (fun _ ↦ 0)
  have hE := envF_ofMachine r m [((Labels.label frameLabel).toBitVec, 20)] (fun _ ↦ 0)
  have hm : Match (Env.ofMachine m [(r.base, 17344), ((Labels.label frameLabel).toBitVec, 20)] (fun _ ↦ 0))
      sA m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, (fun h ↦ by cases h), trivial⟩ ?_
      ?_ ⟨rfl, trivial⟩ trivial trivial
    · show _ = r.base + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hF.1
    · exact ⟨known_ptrX hE hF.2.1, known_ptrX hE h22, trivial⟩
  refine Run.frameFallX r hp hpre b28A_in_code (j' := Sphincs.SphincsVerify.b28Offset + 31) (by decide)
    (by decide) run_b28A (by decide) hK hm hwf hE fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e12 : Run.RegIs m₁ .X12 r.msgPtr := by
    have h := hm₁.regs .X12 _ rfl
    unfold Run.RegIs
    rw [h]
    show Env.load _ 0 72 8 = _
    rw [load_wordX hE h72]
  have hR : BytesAt m.dmem (r.off 720) r.sig.randomizer := hI.2.2.2.2.2.2
  have c1 : BytesAt m₁.dmem (r.off 7520) r.sig.randomizer :=
    copy hm₁ (r := 0) (r' := 0) (o' := 720) (n := 20) rfl (by omega) (by decide)
      (Run.length_randomizer r) hR
  have c2 : BytesAt m₁.dmem (r.off 7540) r.pkBytes :=
    copy hm₁ (r := 0) (r' := 0) (o' := 80) (n := 40) rfl (by omega) (by decide) r.hpk hI.1
  have f16 : BytesAt m.dmem ((Labels.label frameLabel).toBitVec + BitVec.ofNat 64 0)
      (frame.take 16) := by
    have := bytesAt_slice hfd 0 16 (by rw [length_frame]; omega)
    rwa [List.drop_zero] at this
  have c3 : BytesAt m₁.dmem (r.off 7580) (frame.take 16) :=
    copy hm₁ (r := 0) (r' := 1) (o' := 0) (n := 16) rfl (by omega) (by decide)
      (by simp [length_frame]) f16
  refine .done _ ⟨rfl, hK₁, regIs_keep hm₁ rfl h23, regIs_keep hm₁ rfl h24,
    hkb 48 _ (by rw [NativeRustc.length_wordBytes]; decide) (by rw [NativeRustc.length_wordBytes]; decide) h48,
    regIs_ptrX hE hm₁ (y := .X22) (o := 7520) rfl, e12, regIs_lit hm₁ (y := .X8) (c := frameTail) rfl,
    regIs_ptrX hE hm₁ (y := .X0) (o := 14464) rfl, regIs_ptrX hE hm₁ (y := .X1) (o := 16064) rfl,
    regIs_lit hm₁ (y := .X2) (c := 120) rfl, ?_⟩
  exact bytesAt_cat (bytesAt_cat c1 c2 (by simp [Run.length_randomizer])) c3
    (by simp [Run.length_randomizer, r.hpk])

omit [NativeRustcArm.Host] in
theorem Run.dInput_eq (r : Run) : r.dInput =
    ((r.sig.randomizer ++ r.pkBytes ++ frame.take 16).take 72 ++ (frame.drop 12).take 8) ++ r.msg := by
  have hR := Run.length_randomizer r
  have hP := r.hpk
  have e1 : (r.sig.randomizer ++ r.pkBytes ++ frame.take 16).take 72 =
      r.sig.randomizer ++ r.pkBytes ++ frame.take 12 := by
    rw [List.take_append, List.take_of_length_le (by simp [hR, hP]),
      show 72 - (r.sig.randomizer ++ r.pkBytes).length = 12 by simp [hR, hP], List.take_take]
    rfl
  have e2 : frame.take 12 ++ (frame.drop 12).take 8 = frame := by decide
  unfold _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput digestInput
  rw [e1, ← Run.seed_root]
  conv_lhs => rw [← e2]
  simp only [List.append_assoc]

omit [NativeRustcArm.Host] in
theorem Run.length_dInput (r : Run) : r.dInput.length = 120 := by
  unfold _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput digestInput
  simp [Run.length_randomizer, Run.length_seed (r := r), Run.length_root (r := r), length_frame,
    Run.msg, r.hmsg]

/-- **After `b28`**: what the digest keeps, X23 and X24, the word at `48`, `H_msg` at `14464`. -/
@[expose] def Hashed (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X23 (r.off 14464) ∧ Run.RegIs m .X24 (r.off 16064) ∧
    Run.RegIs m .X22 (r.off 7520) ∧
    r.WordAt m 48 (r.addr 740) ∧ BytesAt m.dmem (r.off 14464) r.dg

omit [NativeRustcArm.Host] in
theorem Run.length_dg (r : Run) : r.dg.length = 32 := NativeRustc.length_hashBytes _

/-- **`b28B`**: the message into the input, the copy, then `H_msg`. -/
theorem build_b (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : BuiltA r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b29Offset ∧ Hashed r st.data)
      ⟨m, r.pc (Sphincs.SphincsVerify.b28Offset + 31)⟩ := by
  obtain ⟨hK, h23, h24, h48, h22, h12, h8, h0, h1, h2, hP1⟩ := hA
  have hF := hK.1
  have hmsg := r.msg_bytesAt hpre hF
  have hwf := Run.wf_frame_ext r hpre hF (r.msg_mapped hpre hF).1 (r.pre_msg hpre).2.1
    (r.pre_msg hpre).2.2 (fun _ ↦ 0)
  have hE := envF_ofMachine r m [(r.msgPtr, 40)] (fun _ ↦ 0)
  have hm : Match (Env.ofMachine m [(r.base, 17344), (r.msgPtr, 40)] (fun _ ↦ 0)) sB m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, (fun h ↦ by cases h), trivial⟩ ?_
      ?_ trivial trivial trivial
    · show _ = r.base + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hF.1
    · refine ⟨known_ptrX hE hF.2.1, known_ptrX hE h22, ?_, h8, known_ptrX hE h0, known_ptrX hE h1,
        h2, trivial⟩
      show _ = r.msgPtr + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact h12
  have l1 : (r.sig.randomizer ++ r.pkBytes ++ frame.take 16).length = 76 := by
    simp [Run.length_randomizer, r.hpk, length_frame]
  have lm : r.msg.length = 40 := r.hmsg
  refine Run.hashCallX r hp hpre hc (j' := Sphincs.SphincsVerify.b29Offset) b28B_in_code
    (by decide) run_b28B (by decide) hK hm hwf hE (o := 14464) (d := 16064) (n := 120) rfl rfl
    rfl (by decide) ⟨by decide, by decide⟩ (by decide) (bs := r.dInput) (Run.length_dInput r)
    fun m₁ hm₁ hK₁ hkb ↦ ⟨?_, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ .done _ ⟨rfl, hK₂, ?_, ?_, ?_, ?_, hB₂⟩⟩
  · have p1 : BytesAt m₁.dmem (r.off 16064) ((r.sig.randomizer ++ r.pkBytes ++ frame.take 16).take 72) :=
      copy hm₁ (r := 0) (o := 16064) (r' := 0) (o' := 7520) (n := 72) rfl (by omega)
        (by decide) (by simp [Run.length_randomizer, r.hpk, length_frame]) (by
          have := bytesAt_slice hP1 0 72 (by rw [l1]; omega)
          rw [List.drop_zero, Run.off_add] at this
          rw [Env.base_eq hE.2]
          exact this)
    have hL : ∀ i < 4, BytesAt m.dmem (r.off (7592 + i)) [frame.getD (12 + i) 0] := by
      intro i hi
      have hs := bytesAt_slice hP1 (72 + i) 1 (by rw [l1]; omega)
      rw [Run.off_add, show 7520 + (72 + i) = 7592 + i by omega,
        show 72 + i = (r.sig.randomizer ++ r.pkBytes).length + (12 + i) by
          simp [Run.length_randomizer, r.hpk]; omega, List.drop_length_add_append] at hs
      convert hs using 1
      interval_cases i <;> decide
    have p2 : BytesAt m₁.dmem (r.off 16136) ((frame.drop 12).take 8) := by
      have := hm₁.bytesAt_write (r := 0) (o := 16136) (n := 8) (b := r.base) (sz := 17344) rfl
        (by omega) (v := tailV) (by decide)
      rw [tailV_bytes _ fun i hi ↦ by
        rw [Env.load_of_bytesAt (n := 1) (bs := [frame.getD (12 + i) 0]) rfl
          (by rw [hE.1, Env.base_eq hE.2]; exact hL i hi)]
        simp [Int.ofBytes]] at this
      exact this
    have p3 : BytesAt m₁.dmem (r.off 16144) r.msg := by
      have h0' : BytesAt m.dmem (r.msgPtr + BitVec.ofNat 64 0) r.msg := by simpa [Run.msg] using hmsg
      exact copy hm₁ (r := 0) (o := 16144) (r' := 1) (o' := 0) (n := 40) rfl (by omega)
        (by decide) lm h0'
    rw [Run.dInput_eq]
    exact bytesAt_cat (bytesAt_cat p1 p2 (by simp [Run.length_randomizer, r.hpk, length_frame]))
      p3 (by simp [Run.length_randomizer, r.hpk, length_frame])
  · exact regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h23)
  · exact regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h24)
  · exact regIs_of_saved hS₂ rfl (regIs_ptrX hE hm₁ (y := .X22) (o := 7520) rfl)
  · exact hkc₂ 48 _ (by rw [NativeRustc.length_wordBytes]; decide) (by rw [NativeRustc.length_wordBytes]; decide)
      (hkb 48 _ (by rw [NativeRustc.length_wordBytes]; decide) (by rw [NativeRustc.length_wordBytes]; decide) h48)

end

end NativeRustcArm.SphincsVerifyProof.Digest

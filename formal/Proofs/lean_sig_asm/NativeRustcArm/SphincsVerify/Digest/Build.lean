module

public import NativeRustcArm.SphincsVerify.Digest.Copy
public import NativeRustcArm.SphincsVerify.Digest.Exec
public import Bridge.NativeRustcArm.Rodata.Names
public import NativeRustcArm.Hasher.Bytes

/-!
# The digest's input: `b27`

`b27` builds `R | PK.seed | PK.root | FRAME | M` (132 bytes, `digestInput`) at `6464` and copies it
to `13520` (`memcpy`). `b27A` reads `FRAME` (rodata) and the message's address (`[sp + 192]`),
`b27B` the message: the two read regions are never in one environment.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- The digest input. -/
def _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput (r : Run) : List UInt8 := digestInput r.sig.randomizer r.seed r.pk.root r.msg

end

public section

section
variable {r : Run} [Labels]

omit [Labels] in
theorem bytesAt_cat {d : DataMem} {a b : Nat} {xs ys : List UInt8} (h1 : BytesAt d (r.off a) xs)
    (h2 : BytesAt d (r.off b) ys) (hb : a + xs.length = b) : BytesAt d (r.off a) (xs ++ ys) :=
  bytesAt_append h1 (by rw [Run.off_add, hb]; exact h2)

omit [Labels] in
theorem Run.seed_at {m : MachineData} (hI : r.Inputs m) : BytesAt m.dmem (r.off 248) r.seed := by
  have h := hI.1
  rw [← List.take_append_drop 18 r.pkBytes] at h
  exact bytesAt_append_left h

omit [Labels] in
theorem Run.root_at {m : MachineData} (hI : r.Inputs m) : BytesAt m.dmem (r.off 266) r.pk.root := by
  have h := hI.1
  rw [← List.take_append_drop 18 r.pkBytes] at h
  have := bytesAt_append_right h
  rw [List.length_take, r.hpk, Run.off_add] at this
  exact this

omit [Labels] in
theorem Run.length_seed : r.seed.length = 18 := by
  simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]

omit [Labels] in
theorem Run.length_root : r.pk.root.length = 18 := by
  simp [Run.pk, PublicKey.fromBytes, r.hpk]

omit [Labels] in
theorem length_frame : frame.length = 42 := by decide

end

variable [NativeRustcArm.Host]

/-- **After `b27A`**: the input's first 78 bytes and its last 10 at `6550`, the message's address
in X11, X9 `FRAME`'s bytes `24 .. 32`, the registers `b27B` and the later blocks read. -/
@[expose] def BuiltA (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X21 (r.off 12872) ∧ Run.RegIs m .X23 (r.off 13520) ∧
    Run.RegIs m .X25 (r.off 6464) ∧ Run.RegIs m .X11 r.msgPtr ∧ Run.RegIs m .X0 (r.off 13520) ∧
    Run.RegIs m .X1 (r.off 6464) ∧ Run.RegIs m .X2 (BitVec.ofNat 64 132) ∧
    m.regs.X9.toBitVec = BitVec.ofInt 64 (Int.ofBytes ((frame.drop 24).take 8)) ∧
    BytesAt m.dmem (r.off 6464) (r.sig.randomizer ++ r.seed ++ r.pk.root ++ frame.take 24) ∧
    BytesAt m.dmem (r.off 6550) (frame.drop 32)

/-- **`b27A`**: `R`, `PK.seed`, `PK.root` and `FRAME` into the input. -/
theorem build_a (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hA : r.AtDigest m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc (Sphincs.SphincsVerify.b27Offset + 34) ∧ BuiltA r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b27Offset⟩ := by
  obtain ⟨hF, hI, h192, h21, h22, h23, h25⟩ := hA
  have hK : KeepD r m := ⟨hF, hI⟩
  have hfd := r.frameData hpre hF
  have hmap : Mapped m.dmem (Labels.label frameLabel).toBitVec 42 := by
    have := mapped_of_bytesAt hfd
    rwa [length_frame] at this
  have hnw : NoWrap (Labels.label frameLabel).toBitVec 42 := hpre.2.2.2.1
  have hap : Apart (Labels.label frameLabel).toBitVec 42 (stackBelow r.m0 sphincsStack) sphincsStack :=
    hpre.2.2.2.2.1
  have hwf := Run.wf_frame_ext r hpre hF hmap hnw hap (fun _ ↦ 0)
  have hE := envF_ofMachine r m [((Labels.label frameLabel).toBitVec, 42)] (fun _ ↦ 0)
  have hm : Match (Env.ofMachine m [(r.base, 14592), ((Labels.label frameLabel).toBitVec, 42)] (fun _ ↦ 0))
      sA m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, (fun h ↦ by cases h), trivial⟩ ?_
      ?_ ⟨rfl, trivial⟩ trivial trivial
    · show _ = r.base + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hF.1
    · exact ⟨known_ptrX hE hF.2.1, known_ptrX hE h22, known_ptrX hE h25, trivial⟩
  refine Run.frameFallX r hp hpre b27A_in_code (j' := Sphincs.SphincsVerify.b27Offset + 34) (by decide)
    (by decide) run_b27A (by decide) hK hm hwf hE fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e11 : Run.RegIs m₁ .X11 r.msgPtr := by
    have h := hm₁.regs .X11 _ rfl
    unfold Run.RegIs
    rw [h]
    show Env.load _ 0 192 8 = _
    rw [load_wordX hE h192]
  have e0 := regIs_ptrX hE hm₁ (y := .X0) (o := 13520) rfl
  have e1 := regIs_ptrX hE hm₁ (y := .X1) (o := 6464) rfl
  have e2 := regIs_lit hm₁ (y := .X2) (c := 132) rfl
  have e9 : m₁.regs.X9.toBitVec = BitVec.ofInt 64 (Int.ofBytes ((frame.drop 24).take 8)) := by
    have h := hm₁.regs .X9 _ rfl
    rw [← getXReg_X9', h]
    show Env.load _ 1 24 8 = _
    exact Env.load_of_bytesAt (by simp [length_frame]) (bytesAt_slice hfd 24 8 (by rw [length_frame]; omega))
  have hseed := Run.seed_at hI
  have hroot := Run.root_at hI
  have hR : BytesAt m.dmem (r.off 5916) r.sig.randomizer := hI.2.2.2.2.2.2
  have c1 : BytesAt m₁.dmem (r.off 6464) r.sig.randomizer :=
    copy hm₁ (r := 0) (r' := 0) (o' := 5916) (n := 18) rfl (by omega) (by decide)
      (Run.length_randomizer r) hR
  have c2 : BytesAt m₁.dmem (r.off 6482) r.seed :=
    copy hm₁ (r := 0) (r' := 0) (o' := 248) (n := 18) rfl (by omega) (by decide)
      (Run.length_seed (r := r)) hseed
  have c3 : BytesAt m₁.dmem (r.off 6500) r.pk.root :=
    copy hm₁ (r := 0) (r' := 0) (o' := 266) (n := 18) rfl (by omega) (by decide)
      (Run.length_root (r := r)) hroot
  have f24 : BytesAt m.dmem ((Labels.label frameLabel).toBitVec + BitVec.ofNat 64 0)
      (frame.take 24) := by
    have := bytesAt_slice hfd 0 24 (by rw [length_frame]; omega)
    rwa [List.drop_zero] at this
  have c4 : BytesAt m₁.dmem (r.off 6518) (frame.take 24) :=
    copy hm₁ (r := 0) (r' := 1) (o' := 0) (n := 24) rfl (by omega) (by decide)
      (by simp [length_frame]) f24
  have c5 : BytesAt m₁.dmem (r.off 6550) ((frame.drop 32).take 8) :=
    copy hm₁ (r := 0) (r' := 1) (o' := 32) (n := 8) rfl (by omega) (by decide)
      (by simp [length_frame]) (bytesAt_slice hfd 32 8 (by rw [length_frame]; omega))
  have c6 : BytesAt m₁.dmem (r.off 6558) (frame.drop 40) :=
    bytesAt_lit hm₁ (r := 0) (o := 6558) (n := 2) (v := 12340) rfl (by omega) (by decide) (by decide)
  refine .done _ ⟨rfl, hK₁, regIs_keep hm₁ rfl h21, regIs_keep hm₁ rfl h23,
    regIs_ptrX hE hm₁ (y := .X25) (o := 6464) rfl, e11, e0, e1, e2, e9, ?_, ?_⟩
  · refine bytesAt_cat (bytesAt_cat (bytesAt_cat c1 c2 (by simp [Run.length_randomizer])) c3
      (by simp [Run.length_randomizer, Run.length_seed])) c4 (by simp [Run.length_randomizer,
        Run.length_seed, Run.length_root])
  · have := bytesAt_cat c5 c6 (by simp [length_frame])
    rwa [show (frame.drop 32).take 8 ++ frame.drop 40 = frame.drop 32 by decide] at this

omit [NativeRustcArm.Host] in
/-- A word's bytes read back. -/
theorem map_byteOf_ofBytes (bs : List UInt8) (hn : bs.length = 8) :
    (List.range 8).map (byteOf (BitVec.ofInt 64 (Int.ofBytes bs))) = bs := by
  apply List.ext_getElem (by simp [hn])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [Hasher.byteOf_ofBytes_of_le bs (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

omit [NativeRustcArm.Host] in
theorem frame_split : frame.take 24 ++ ((frame.drop 24).take 8 ++ frame.drop 32) = frame := by
  decide

omit [NativeRustcArm.Host] in
theorem Run.dInput_eq (r : Run) : r.dInput =
    (r.sig.randomizer ++ r.seed ++ r.pk.root ++ frame.take 24 ++ (frame.drop 24).take 8 ++
      frame.drop 32) ++ r.msg := by
  unfold _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput digestInput
  conv_lhs => rw [← frame_split]
  simp only [List.append_assoc]

omit [NativeRustcArm.Host] in
theorem Run.length_dInput (r : Run) : r.dInput.length = 132 := by
  rw [Run.dInput_eq]
  simp [Run.length_randomizer, Run.length_seed (r := r), Run.length_root (r := r), length_frame,
    Run.msg, r.hmsg]

/-- **After `b27`**: what the digest keeps, X21, X23 and X25, the digest input copied to `13520`. -/
@[expose] def Built (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X21 (r.off 12872) ∧ Run.RegIs m .X23 (r.off 13520) ∧
    Run.RegIs m .X25 (r.off 6464) ∧ BytesAt m.dmem (r.off 13520) r.dInput

/-- **`b27B`**: the message into the input, then the copy. -/
theorem build_b (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : BuiltA r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b28Offset ∧ Built r st.data)
      ⟨m, r.pc (Sphincs.SphincsVerify.b27Offset + 34)⟩ := by
  obtain ⟨hK, h21, h23, h25, h11, h0, h1, h2, h9, hP1, hP3⟩ := hA
  have hF := hK.1
  have hmsg := r.msg_bytesAt hpre hF
  have hwf := Run.wf_frame_ext r hpre hF (r.msg_mapped hpre hF).1 (r.pre_msg hpre).2.1
    (r.pre_msg hpre).2.2 (fun _ ↦ m.regs.X9.toBitVec)
  have hE := envF_ofMachine r m [(r.msgPtr, 36)] (fun _ ↦ m.regs.X9.toBitVec)
  have hm : Match (Env.ofMachine m [(r.base, 14592), (r.msgPtr, 36)] (fun _ ↦ m.regs.X9.toBitVec))
      sB m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, (fun h ↦ by cases h), trivial⟩ ?_
      ?_ trivial trivial trivial
    · show _ = r.base + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hF.1
    · refine ⟨known_ptrX hE hF.2.1, known_ptrX hE h0, known_ptrX hE h1, h2, rfl, ?_,
        known_ptrX hE h25, trivial⟩
      show _ = r.msgPtr + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact h11
  have l1 : (r.sig.randomizer ++ r.seed ++ r.pk.root ++ frame.take 24).length = 78 := by
    simp [Run.length_randomizer, Run.length_seed (r := r), Run.length_root (r := r), length_frame]
  have l3 : (frame.drop 32).length = 10 := by decide
  have lm : r.msg.length = 36 := r.hmsg
  refine Run.memcpyCallX r hp hpre hc (j' := Sphincs.SphincsVerify.b28Offset) b27B_in_code
    (by decide) run_b27B (by decide) hK hm hwf hE (a := 13520) (b := 6464) (n := 132) rfl rfl
    rfl ⟨by decide, by decide⟩ (by decide) (by decide) (bs := r.dInput) (Run.length_dInput r)
    fun m₁ hm₁ hK₁ hkb ↦ ⟨?_, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ .done _ ⟨rfl, hK₂, ?_, ?_, ?_, hB₂⟩⟩
  · have p1 := hkb 6464 _ (by omega) (by rw [l1]; decide) hP1
    have p3 := hkb 6550 _ (by omega) (by rw [l3]; decide) hP3
    have p2 : BytesAt m₁.dmem (r.off 6542) ((frame.drop 24).take 8) := by
      have := hm₁.bytesAt_write (r := 0) (o := 6542) (n := 8) (b := r.base) (sz := 14592) rfl
        (by omega) (v := .var 0) (by decide)
      have hv : Sym.eval (Env.ofMachine m [(r.base, 14592), (r.msgPtr, 36)]
          (fun _ ↦ m.regs.X9.toBitVec)) (.var 0) =
          BitVec.ofInt 64 (Int.ofBytes ((frame.drop 24).take 8)) := h9
      rw [hv, map_byteOf_ofBytes _ (by simp [length_frame])] at this
      exact this
    have p4 : BytesAt m₁.dmem (r.off 6560) r.msg := by
      have h0' : BytesAt m.dmem (r.msgPtr + BitVec.ofNat 64 0) r.msg := by simpa [Run.msg] using hmsg
      exact copy hm₁ (r := 0) (o := 6560) (r' := 1) (o' := 0) (n := 36) rfl (by omega)
        (by decide) lm h0'
    rw [Run.dInput_eq]
    have l2 : ((frame.drop 24).take 8).length = 8 := by decide
    exact bytesAt_cat (bytesAt_cat (bytesAt_cat p1 p2 (by rw [l1])) p3
      (by rw [List.length_append, l1, l2])) p4 (by rw [List.length_append, List.length_append, l1, l2, l3])
  · exact regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h21)
  · exact regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h23)
  · exact regIs_of_saved hS₂ rfl (regIs_ptrX hE hm₁ (y := .X25) (o := 6464) rfl)

/-- **`b27`**: the digest input at `13520`. -/
theorem build_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : r.AtDigest m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b28Offset ∧ Built r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b27Offset⟩ :=
  Run.stage r (build_a r hp hpre hA) fun _ h ↦ build_b r hp hpre hc h

end

end NativeRustcArm.SphincsVerifyProof.Digest
